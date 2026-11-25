-- TODO: Use state monad. o_O
{-# OPTIONS_GHC -Wno-unrecognised-pragmas #-}
{-# HLINT ignore "Redundant pure" #-}

module DefinitionElaboration where

import qualified Presyntax as R
import Presyntax (RClause(..), RPattern(..), RPatterns)
import Common
import Syntax
import Value
import Definition
import qualified Elaboration as E
import Evaluation
import Cxt
import Cxt.Type
import qualified Data.Map.Strict as M
import Errors
import Control.Exception
import Control.Monad (forM, when, unless, join, forM_)
import GHC.Stack (HasCallStack)
import Pretty
import Data.IORef (readIORef)
import Metacontext
import Debug.Trace (trace)
import GHC.IO (unsafePerformIO)
import Data.Bifunctor
import qualified Unification as U

checkFunc1 :: HasGlobal => Cxt -> RFuncDef -> IO FuncDef
checkFunc1 ctx (RFuncDef func_name func_typ cls) = do
  func_typ' <- E.inferSort ctx func_typ -- TODO: typed meta, use this info
  let func_typ'' = nf (env ctx) func_typ'
  unless (noMetas func_typ'') $ do
    throwIO $ DefError ctx $ UnsolvedMetaInFuncDef func_name
  let go = \case
        [] -> pure []
        (rcls : rrest) -> do
          cls <- E.checkCls ctx func_name func_typ'' rcls
          rest <- go rrest
          pure $ cls : rest
  cls' <- go cls
  pure $ FuncDef func_name func_typ'' cls'

insertFunc :: Defs -> FuncDef -> Defs
insertFunc defs func = M.insert (funcName func) (DefFunc func) defs

checkFunc ::  HasGlobal => Cxt -> RFuncDef -> IO FuncDef
checkFunc ctx rfun = do
  m <- readIORef nextMeta
  prefun <- checkFunc1 ctx (rfun {funcClausesR = []}) -- this allowing recursion.
  fun <- withDefs (M.insert (funcNameR rfun) (DefFunc prefun) ?defs) $ checkFunc1 ctx rfun
  -- TODO : Check Coverage.
  -- putStrLn $ showFunc fun
  pure fun

unfoldPi :: Tm -> (Telescope, Tm)
unfoldPi (Pi x i t b) = first ((x, i, t) :) (unfoldPi $ unEl b)
unfoldPi b = ([], b)


-- Check Data Definitions
----------------------------
insertData :: Defs -> DataDef -> Defs
insertData defs dat = M.insert (dataName dat) (DefData dat) defs

checkTelesope :: HasGlobal => SourcePos -> R.RTelescope -> IO (Telescope, Cxt)
checkTelesope s = go (emptyCxt s) where
  go cxt = \case 
    [] -> pure ([], cxt)
    (x, i, t) : rest -> do
      t' <- E.inferSort cxt t
      let tv = evalCxt cxt t'
      let cxt' = bind cxt x tv
      (rest', cxt'') <- go cxt' rest
      pure ((x, i, t') : rest', cxt'')

checkData :: HasCallStack => SourcePos -> Defs -> QITInfo -> RDataDef -> IO (Defs, QITInfo, Cxt, Spine)
checkData s defs qiti rdat = withGlobal defs qiti $ do
    (tel, cxt) <- checkTelesope s (dataParamR rdat)
    ix_ty <- withGlobal defs qiti (E.check cxt (dataIxR rdat) (VEl VType SType)) >>= checkIx . nf (env cxt)
    -- (snd -> ix_ty) <- checkTelescope  ()
    let dat_head = DataDef (dataNameR rdat) tel ix_ty [] (isQITR rdat)
    let defs' = insertData defs dat_head
    let param = reverse $ zipWith (\x (_, i, t) -> (VVar (Lvl x), i)) [0 .. length tel - 1] tel
    (res_defs, res_qiti) <- checkConss cxt param defs' qiti dat_head (dataConsR rdat)
    pure (res_defs, res_qiti, cxt, param)
  where
    checkIx :: Tm -> IO Telescope
    checkIx tm = case unfoldPi tm of
      (ix, Type) -> pure ix
      _ -> throwIO $ DefError (emptyCxt s) $ DataMustInU (dataNameR rdat)

-- There might be path constructors in the list
checkConss :: Cxt -> Spine -> Defs -> QITInfo -> DataDef -> [(Name, R.Tm)] -> IO (Defs, QITInfo)
checkConss cxt param defs qiti dat = \case
  [] -> pure (defs, qiti)
  (c, t) : rest -> withGlobal defs qiti $ do
    t' <- nf (env cxt) <$> E.inferSort cxt t
    cons <- checkCons cxt param defs qiti dat (c, unEl t')
    case cons of
      Left (c, ts, ix) -> do
        let dat' = dat {dataCons = dataCons dat ++ [(c, ts, ix)]}
        checkConss cxt param (insertCons (insertData defs dat') (getConstructors dat')) qiti dat' rest
      Right eqcons -> do
        let qiti' = insertEqConQ eqcons qiti
        let defs' = insertEqConD eqcons defs
        checkConss cxt param defs' qiti' dat rest

checkCons :: Cxt -> Spine -> Defs -> QITInfo -> DataDef -> (Name, Tm) -> IO (Either (Name, Telescope, TSpine) EqCons)
checkCons cxt param defs qitInfo dat (c, ty) = do
  case go ty of
    Nothing -> throwIO $ DefError cxt $ ConstructorMustReturnData c
    Just (ispath, ts, args)
      | not ispath -> do
        -- here args are param and indexes
        checkParam ts args
        pure $ Left (c, ts, drop (length param) args)
      | ispath && isQIT dat -> do
        let [(a, Impl), (lhs, Expl), (rhs, Expl)] = args -- lhs =_{a} rhs
        case goApp a of
          Just (ispath', ix)
            | not ispath' -> do
              -- here ix are param and indexes
              checkParam ts ix
              pure $ Right $ EqCons dat c ts lhs rhs (drop (length param) ix)
            | otherwise   -> throwIO $ DefError cxt $ HigherDimensionalDataNotSupported (dataName dat) c
          Nothing -> throwIO $ DefError cxt $ ConstructorMustReturnData c
      | otherwise -> throwIO $ DefError cxt $ NonQITCan'tHaveEqCons (dataName dat) c
  where
    -- Θ, Δ ⊢ args, check that the first |Θ| arguments are exactly the parameters Θ
    checkParam :: Telescope -> TSpine -> IO ()
    checkParam ts args = do
      let ?defs    = defs
      let ?qitInfo = qitInfo
      let cxt'     = foldl (\cx (x, _, t) -> bind cx x (evalCxt cx t)) cxt ts
      let sp       = eval (env cxt') $ take (length param) args
      let data_ty  = evalCxt cxt' $ dataType dat
      U.unifySpCxt cxt' param sp data_ty

    go :: Tm -> Maybe (Bool, Telescope, TSpine)
    go tm = do
      let (ts, r) = unfoldPi tm
      (ispath, as) <- goApp r
      pure (ispath, ts, as)

    goApp :: Tm -> Maybe (Bool, TSpine)
    goApp (App a b i) = do
      (ispath, as) <- goApp a
      pure (ispath, as ++ [(b,i)])
    goApp (Call n)
      | n == dataName dat = Just (False, [])
    goApp (Prim Oeq) = Just (True, [])
    goApp _ = Nothing

getConstructors :: DataDef -> [(Name, ConsDef)]
getConstructors dat = map go (dataCons dat) where
  go (c, ts, ix) = (c, ConsDef c dat (getConsType dat ts ix))

checkProg' :: HasCallStack => Defs -> QITInfo -> Program -> IO (Defs, QITInfo)
checkProg' defs qiti [] = do
  -- At the end of a program, we check coverage for every apd clause
  cls <- readIORef opnCls
  forM_ (M.keys cls) $ \fn -> withGlobal defs qiti $ do
    res <- E.checkApdCover fn
    case res of
      Left E.MeetIDKCons -> error "meet idk case in apd coverage checking"
      Left (E.CoverMissPat ps) -> do
        putStrLn $ "There are unclosing congruences for function " ++ fn
        putStrLn $ "Missing the following " ++ show (length ps) ++ " pattern(s):"
        forM_ ps $ \sp ->
          putStrLn $ " " ++ printSp sp
      Right () -> do
        removeCls fn
  pure (defs, qiti)

checkProg' defs qiti ((sp, d):ds) = case d of
  RDefFunc d -> do
    f <- withGlobal defs qiti $ checkFunc (emptyCxt sp) d
    -- Coverage Check
    let defs' = insertFunc defs f
    checkFuncCover sp defs' qiti (funcName f)
    checkProg' defs' qiti ds
  RDefData d -> do
    (defs', qiti', _, _) <- checkData sp defs qiti d
    -- putStrLn $ showDefs defs'
    checkProg' defs' qiti' ds
  RDefApd d -> do
    (defs', qiti') <- checkApd sp defs qiti d
    checkProg' defs' qiti' ds
  RDefMutual mb -> do
    let sigs = mutualSig mb
    let bodys = mutualBody mb
    (defs', headers) <- insertMutualSig (defs, qiti) sigs
    (defs'', qiti'') <- insertMutualBody defs' qiti headers bodys
    -- Coverage Check 
    forM_ sigs $ \ (_, h) -> case h of
      RFunHeader name _ -> checkFuncCover sp defs'' qiti name
      _ -> pure ()
    checkProg' defs'' qiti'' ds
  RCommand c -> checkCommand defs qiti c >> checkProg' defs qiti ds

checkCommand :: Defs -> QITInfo -> Command -> IO ()
checkCommand defs qiti c = withGlobal defs qiti $ case c of
  CmdPrint t -> do
    (inferred, _) <- E.infer (emptyCxt (initialPos "TODO")) t
    putStrLn $ "Inferred type: " ++ showTm (emptyCxt (initialPos "TODO")) (zonk inferred)
  CmdCheck t (Just m) -> do
    m' <- eval [] <$> E.inferSort (emptyCxt (initialPos "TODO")) m
    t <- E.check (emptyCxt (initialPos "TODO")) t m'
    putStrLn $
      "Checked term: " ++ showTm (emptyCxt (initialPos "TODO")) (zonk t) ++
      " : " ++ showValFull (emptyCxt (initialPos "TODO")) (zonk $ unVEl m') ++
      " : " ++ show (getVSort m')
  CmdCheck t Nothing -> do
    (inferred, ty) <- E.infer (emptyCxt (initialPos "TODO")) t
    putStrLn $ "Inferred type: " ++ showTm (emptyCxt (initialPos "TODO")) (zonk inferred) ++
      " : " ++ showValFull (emptyCxt (initialPos "TODO")) (zonk $ unVEl ty) ++
      " : " ++ show (zonk $ getVSort ty)
  CmdFail d -> do
    putStrLn "Unsupported command."


checkApd :: SourcePos -> Defs -> QITInfo -> RApdDef -> IO (Defs, QITInfo)
checkApd srcpos defs qiti (RApdDef f []) = pure (defs, qiti)
checkApd srcpos defs qiti (RApdDef f (c:cs)) = do
  case M.lookup f defs of
    Just (DefFunc fdef) -> do
      state' <- checkApdCls srcpos defs qiti fdef c
      uncurry (checkApd srcpos) state' (RApdDef f cs)
    _ -> throwIO $ DefError (emptyCxt srcpos) $ NameNotFoundOrMismatch f

-- apd (f ps) {x} {y} e = rhs
checkApdCls :: SourcePos -> Defs -> QITInfo -> FuncDef -> RApdClause -> IO (Defs, QITInfo)
checkApdCls srcpos defs qiti f (RApdClause (R.RPat f' ps) [] rhs) =
  throwIO $ DefError (emptyCxt srcpos) $ DefiningApdForNonQITElim f' ""
checkApdCls srcpos defs qiti f (RApdClause (R.RPat f' ps) pxye rhs)
  | funcName f /= f' = throwIO $ DefError (emptyCxt srcpos) $ DefiningApdForWrongFunction (funcName f) f'
  | fst (last pxye) /= Right Expl = throwIO $ DefError (emptyCxt srcpos) $ DefiningApdForNonQITElim (funcName f) (show pxye)
  | otherwise = withGlobal defs qiti $ do
    let cxt = emptyCxt srcpos
    let vty = eval [] (funcType f)
    (ps', cxt', rty) <- E.checkPat False cxt ps vty
    -- Maybe I should check if the pattern given by user is in the canidate patterns of the function.
    -- But seems not necessary
    case unVEl $ force rty of
      VPi x Expl a@(VEl (VData d sp) _) b bsort | isQIT d  -> do
        -- make the type of ... {x} {y} e = rhs, and then check pattern
        -- {x : a} {y : a} (e : x ~{a} y) -> cast [b x] [b y] (apd {A} {λ _ → U} {x} {y} B e) (f ps x) ~{b y} f ps y
        let x = lvl cxt'
        let y = x + 1
        let e = y + 1
        let bx = b $$ VVar x -- b x
        let by = b $$ VVar y -- b y
        let et = vAppSp (VPrim Oeq [] RNeutral) ([] :> (unVEl a, Impl) :> (VVar x, Expl) :> (VVar y, Expl)) -- x ~{a} y
        let fps = PatFunc (funcName f) ps' -- f ps 
        let fpsv = p2v (lvl cxt) fps       -- f ps
        let lhs_eq = vAppSp (VPrim Cast [] RNeutral) -- cast [b x] [b y] (apd B e) (f ps x)
                    ([] :> (bx, CastIcit) :> (by, CastIcit)
                        :> (vAppSp (VPrim Apd [] RNeutral) -- This part is proof-irrelevant actually.
                              ([] :> (unVEl $ a, Impl) :> (VLam "_" Expl (Closure [] Type), Impl)
                                  :> (VVar x, Impl) :> (VVar y, Impl)
                                  :> (VLam "x" Expl b, Expl) :> (VVar e, Expl))
                          , Expl)
                        :> (vApp fpsv (VVar x) Expl, Expl))
        let rhs_eq = vApp fpsv (VVar y) Expl -- f ps y
        -- rhs of clause, not the rhs of the equation
        let rhs_ty = vAppSp (VPrim Oeq [] RNeutral) ([] :> (by, Impl) :> (lhs_eq, Expl) :> (rhs_eq, Expl)) -- lhs_eq ~{b y} rhs_eq : Prop
        let xenv = x
        let yenv =  xenv + 1
        let eenv = yenv + 1
        let rhsenv = eenv + 1
        let rhs_tyQ = El (quote rhsenv rhs_ty) SProp
        let pie = Pi "e" Expl (El (quote eenv et) SProp) rhs_tyQ
        let piy = Pi "y" Impl (quote yenv a) (mkProp pie)
        let pix = Pi "x" Impl (quote xenv a) (mkProp piy)
        (pxye', cxt'', rhs_ty') <- E.checkPat False cxt' pxye (evalCxt cxt' (mkProp pix))
        rhs <- E.check cxt'' rhs rhs_ty' -- it is a proof-irrelevant term
        let fpsxye = (fps, Expl) : pxye'
        let qiti' = insertApd (funcName f) fpsxye (Clause fpsxye rhs) qiti
        pure (defs, qiti')
      _ -> throwIO $ DefError cxt $ DefiningApdForNonQITElim (funcName f) (show ps')

-- Interleaved
---------------

data Header 
  = FunHeader Name
  | DataHeader Name Cxt Spine

addCons :: Cxt -> Spine -> (Defs, QITInfo) -> Name ->  [(Name, R.Tm)] -> IO (Defs, QITInfo)
addCons cxt param (defs, qiti) name =
  case M.lookup name defs of
    Just (DefData d) -> go (defs, qiti) d
    _ -> error "impossible"
  where
    go :: (Defs, QITInfo) -> DataDef -> [(Name, R.Tm)] -> IO (Defs, QITInfo)
    go (defs, qiti) d = \case
      [] -> do
        let defs1 = M.insert name (DefData d) defs
        let defs2 = insertCons defs1 (getConstructors d)
        pure (defs2, qiti)
      (c, t) : cs -> do
        let ?defs = defs
        let ?qitInfo = qiti
        t' <- nf (env cxt)  <$> E.inferSort cxt t
        cons <- checkCons cxt param defs qiti d (c, unEl t')
        case cons of
          Left cons -> do
            let d' = d { dataCons = dataCons d ++ [cons] }
            go (M.insert name (DefData d') defs, qiti) d' cs
          Right eqcons -> do
            let qiti' = insertEqConQ eqcons qiti
            let defs' = insertEqConD eqcons defs
            go (defs', qiti') d cs

addFunCls :: SourcePos -> Defs -> QITInfo -> Name -> [R.RClause] -> IO Defs
addFunCls srcpos defs qiti name = case M.lookup name defs of {Just (DefFunc f) -> go defs f; _ -> error "impossibles"} where
  go defs f = \case
    [] -> pure $ M.insert name (DefFunc f) defs
    (c:cs) -> withGlobal defs qiti $ do
      cls <- E.checkCls (emptyCxt srcpos) (funcName f) (funcType f) c
      let f' = f {funcClauses = funcClauses f ++ [cls]}
      go defs f' cs


insertMutualSig :: (Defs, QITInfo) -> [(SourcePos, RHeader)] -> IO (Defs, [Header])
insertMutualSig (defs, qiti) = \case
  [] -> pure (defs, [])
  (sp, h) : rest -> case h of
    RFunHeader name ty -> withGlobal defs qiti $ do
      f <- checkFunc1 (emptyCxt sp) (RFuncDef name ty []) 
      (defs, h) <- insertMutualSig (insertFunc defs f, qiti) rest
      pure (defs, FunHeader name : h)
    RDataHeader name isqit param ty -> do
      (defs', qiti, cxt, param) <- checkData sp defs qiti (RDataDef name param ty [] isqit)
      (defs, h) <- insertMutualSig (defs', qiti) rest
      pure (defs, DataHeader name cxt param : h)

lookupHeader :: Cxt -> Name -> [Header] -> IO Header
lookupHeader cxt n = \case
  [] -> throwIO $ DefError cxt $ NameNotFoundOrMismatch n
  (h:hs) -> case h of
    FunHeader  name           | name == n -> pure h
    DataHeader name cxt param | name == n -> pure h
    _ -> lookupHeader cxt n hs

insertMutualBody :: Defs -> QITInfo -> [Header] -> [(SourcePos, Body)] -> IO (Defs, QITInfo)
insertMutualBody defs qiti headers = \case
  [] -> pure (defs, qiti)
  (sp, b) : rest -> case b of
    FunBody name cls -> withGlobal defs qiti $ do
      h <- lookupHeader (emptyCxt sp) name headers
      case h of
        FunHeader _ -> do
          defs' <- addFunCls sp defs qiti name cls
          insertMutualBody defs' qiti headers rest
        _ -> throwIO $ DefError (emptyCxt sp) $ NameNotFoundOrMismatch name
    DataBody name cons -> do
      h <- lookupHeader (emptyCxt sp) name headers
      case h of
        DataHeader _ cxt param -> do
          (defs', qiti') <- addCons cxt param (defs, qiti) name cons
          insertMutualBody defs' qiti' headers rest
        _ -> throwIO $ DefError (emptyCxt sp) $ NameNotFoundOrMismatch name

checkProg :: HasCallStack => String -> Defs -> QITInfo -> Program -> IO (Defs, QITInfo)
checkProg src defs qiti prog = checkProg' defs qiti prog `catch` \ e -> do
  displayError src e
  throwIO e

-- Coverage Checking
-------------------------------

checkFuncCover :: SourcePos -> Defs -> QITInfo -> Name -> IO ()
checkFuncCover srcpos defs qiti fname = do
    case checkFuncCover' srcpos defs qiti fname of
      Left (E.CoverMissPat ps) -> do
        putStrLn $ "Error: function " ++ fname ++ " is not exhaustive."
        putStrLn $ "Missing the following " ++ show (length ps) ++ " pattern(s):"
        forM_ ps $ \sp ->
          putStrLn $ " " ++ printSp sp
      Left E.MeetIDKCons -> putStrLn $ "Error: cannot check exhaustiveness for function " ++ fname ++ " due to unknown existance of some constructors."
      Right () -> pure () -- putStrLn ("Function " ++ fname) >> E.reportOpnCls

checkFuncCover' :: SourcePos -> Defs -> QITInfo -> Name -> Either E.CoverCheckingError ()
checkFuncCover' srcpos defs qiti fname = withGlobal defs qiti $ do
    case M.lookup fname defs of
      Just (DefFunc f@(FuncDef _ fty (map clausePatterns -> ps))) -> do
        E.checkCover True (emptyCxt srcpos) f (unVEl $ eval [] fty) (arity f) ps
      _ -> error " impossible"