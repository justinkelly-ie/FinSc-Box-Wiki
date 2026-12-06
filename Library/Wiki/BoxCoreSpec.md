# FinSc-Box Core Literate Specification

This literate specification tests the pure, minimal foundation of **FinSc-Box**:
the height-cached AVL tree `Box v k`, arbitrary parent-child nested `Box (Box v b) a` operators, `RecBox c`, streaming peel-work views, and conservative quadratic exchanges.

```idris
module Wiki.BoxCoreSpec

import FinScBox

%default total
```

## 1. Zero Annihilation & Canonical Vacuum

The empty vacuum multiset is identically canonical and norm zero:

```idris
public export
0 prfBoxCoreEmptyNormZero : totalMassRecBox (the (RecBox BoxInt) FinScBox.RecBox.emptyRecBox) = MkBoxInt 0
prfBoxCoreEmptyNormZero = Refl

public export
0 prfBoxCoreEmptyCanonical : isCanonicalRecBox (the (RecBox BoxInt) FinScBox.RecBox.emptyRecBox) = True
prfBoxCoreEmptyCanonical = Refl
```

## 2. Wildberger Equilateral Triple Spread Invariant

Three symmetric edges of equal rational spread $s = 3/4$ satisfy Wildberger's Triple Spread Formula with zero transcendental functions:
$$(s_1 + s_2 + s_3)^2 = 2(s_1^2 + s_2^2 + s_3^2) + 4 s_1 s_2 s_3$$

```idris
public export
0 prfWikiTripleSpread :
  (let sNum = 3
       sDen = 4
       lhs = (3 * sNum) * (3 * sNum) * (sDen * sDen)
       rhs1 = 2 * (3 * (sNum * sNum)) * (sDen * sDen)
       rhs2 = 4 * (sNum * sNum * sNum) * sDen
   in lhs == rhs1 + rhs2) = True
prfWikiTripleSpread = Refl
```

## 3. Canonical Multiset Codec & Black/Red Zoom Laws

The `FinScBox.MultisetCodec` and `FinScBox.BlackRedZoom` modules preserve canonical serialization parity and exact wrap/unwrap & Laurent-shift round-trips at `QTT 0`:

```idris
public export
0 prfBoxCoreCodecRoundTrip :
  (let b1 = FinScBox.RecBox.scalarKeyRecBox 1
   in case FinScBox.MultisetCodec.parseRecBox
             (FinScBox.MultisetCodec.renderRecBox b1) of
        Just m  => m == b1
        Nothing => False) = True
prfBoxCoreCodecRoundTrip = Refl

public export
0 prfBoxCoreZoomSpaceRoundTrip :
  (zoomSpace (redShift 1) (zoomSpace (blackShift 1) FinScBox.BlackRedZoom.sampleUnitPairRecBox)
   == FinScBox.BlackRedZoom.sampleUnitPairRecBox) = True
prfBoxCoreZoomSpaceRoundTrip = Refl

public export
0 prfBoxCoreExternalLensNonPerturbing :
  FinScBox.Lenses.applyExternalLens
    (FinScBox.Lenses.zoomedRecBoxLens (blackShift 1) FinScBox.RecBox.emptyRecBox (\m => m))
    FinScBox.BlackRedZoom.sampleUnitPairRecBox
  = zoomSpace (blackShift 1) FinScBox.BlackRedZoom.sampleUnitPairRecBox
prfBoxCoreExternalLensNonPerturbing = prfExternalLensSpaceZoomMatches

public export
0 prfBoxCoreTdivPosAndOdd :
  (FinScBox.BoxInt.tdivPosBox (MkBoxInt (-73)) 25 == MkBoxInt (-2) &&
   FinScBox.BoxInt.tdiv2Box (MkBoxInt (-14)) == MkBoxInt (-7) &&
   FinScBox.BoxInt.isOddBox (MkBoxInt (-7)) &&
   not (FinScBox.BoxInt.isOddBox (MkBoxInt 24))) = True
prfBoxCoreTdivPosAndOdd = Refl

public export
checkEuclidCase : Integer -> Integer -> Integer -> Integer -> Bool
checkEuclidCase a b q r =
  (FinScBox.BoxInt.divBox (MkBoxInt a) (MkBoxInt b) == MkBoxInt q) &&
  (FinScBox.BoxInt.modBox (MkBoxInt a) (MkBoxInt b) == MkBoxInt r)

public export
0 prfBoxCoreEuclidDivMod :
  (checkEuclidCase 7 3 2 1 &&
   checkEuclidCase (-7) 3 (-3) 2 &&
   checkEuclidCase 7 (-3) (-2) 1 &&
   checkEuclidCase (-7) (-3) 3 2 &&
   checkEuclidCase (-6) 3 (-2) 0 &&
   checkEuclidCase 6 (-3) (-2) 0 &&
   checkEuclidCase (-6) (-3) 2 0 &&
   checkEuclidCase 7 0 0 0) = True
prfBoxCoreEuclidDivMod = Refl

public export
0 prfBoxCoreIntegralDivMod :
  (div (MkBoxInt (-7)) (MkBoxInt 3), mod (MkBoxInt (-7)) (MkBoxInt 3))
  = (MkBoxInt (-3), MkBoxInt 2)
prfBoxCoreIntegralDivMod = Refl

public export
0 prfBoxCoreAntisymEdgeZeroSum :
  (let e = FinScBox.Box.setMirroredEdge negWeight (the (Space 1) [1]) [2] (MkBoxInt 9) BoxLeaf
   in (FinScBox.Box.totalMassBox (FinScBox.Box.contractRNested e) == MkBoxInt 0) &&
      FinScBox.Box.isAntisymNested e) = True
prfBoxCoreAntisymEdgeZeroSum = Refl

public export
0 prfBoxCoreUnitAxes2D :
  (let axes2 = the (Box MultisetBit (Fin 2)) (FinScBox.Box.setBox (FS FZ) OneBit (FinScBox.Box.singletonBox FZ OneBit))
       st    = the (Box BoxInt (Space 2)) (FinScBox.Box.unitStencilBox (unitSpace {n = 2}) axes2)
       p     = FinScBox.Box.singletonBox (the (Space 2) [3, -2]) (MkBoxInt 5)
       c     = FinScBox.Box.mulBoxWith p st
   in (FinScBox.Box.lookupBox (the (Space 2) [4, -2]) c == MkBoxInt 5) &&
      (FinScBox.Box.lookupBox (the (Space 2) [2, -2]) c == MkBoxInt 5) &&
      (FinScBox.Box.lookupBox (the (Space 2) [3, -1]) c == MkBoxInt 5) &&
      (FinScBox.Box.lookupBox (the (Space 2) [3, -3]) c == MkBoxInt 5) &&
      (FinScBox.Box.totalMassBox c == MkBoxInt 20)) = True
prfBoxCoreUnitAxes2D = Refl

public export
0 prfBoxCoreExchangeQuadratic7 :
  (let r  = FinScBox.QuadraticExchange.exchangeQuadratic 7 100 (-43) 80
       a1 = r.valA
       b1 = r.valB
       u1 = r.valU
       e0 = 2 * (100 * 100 + (-43) * (-43)) + 80 * 80
       e1 = 2 * (a1 * a1 + b1 * b1) + u1 * u1
   in (a1 + b1 == 57) && (e1 <= e0)) = True
prfBoxCoreExchangeQuadratic7 = Refl

public export
0 prfBoxCoreRdivPosBox :
  (FinScBox.BoxInt.rdivPosBox (MkBoxInt 13) 25 == MkBoxInt 1 &&
   FinScBox.BoxInt.rdivPosBox (MkBoxInt (-13)) 25 == MkBoxInt (-1) &&
   FinScBox.BoxInt.rdivPosBox (MkBoxInt 12) 25 == MkBoxInt 0) = True
prfBoxCoreRdivPosBox = Refl

public export
0 prfBoxCoreActNestedR :
  (let m = the (Box (Box BoxInt (Fin 2)) (Fin 2))
             (FinScBox.Box.fromListNestedBox
                [ (FZ, FZ, MkBoxInt 2)
                , (FZ, FS FZ, MkBoxInt (-3))
                , (FS FZ, FZ, MkBoxInt 5)
                ])
       v = the (Box BoxInt (Fin 2)) (FinScBox.Box.setBox (FS FZ) (MkBoxInt 4) (FinScBox.Box.singletonBox FZ (MkBoxInt 10)))
       r = FinScBox.Box.actNestedR m v
   in (FinScBox.Box.lookupBox FZ r == MkBoxInt 8) &&
      (FinScBox.Box.lookupBox (FS FZ) r == MkBoxInt 50)) = True
prfBoxCoreActNestedR = Refl

public export
0 prfBoxCoreExchangeQuadraticSymmetry :
  (let rPos = FinScBox.QuadraticExchange.exchangeQuadratic (MkBoxInt 7) (MkBoxInt 100) (MkBoxInt (-43)) (MkBoxInt 80)
       rNeg = FinScBox.QuadraticExchange.exchangeQuadratic (MkBoxInt 7) (MkBoxInt (-100)) (MkBoxInt 43) (MkBoxInt (-80))
   in (rNeg.valA == negBox rPos.valA) &&
      (rNeg.valB == negBox rPos.valB) &&
      (rNeg.valU == negBox rPos.valU)) = True
prfBoxCoreExchangeQuadraticSymmetry = Refl

public export
checkNestedShiftAndPart : Bool
checkNestedShiftAndPart =
  let a     = the (Space 2) [0, 0]
      b     = the (Space 2) [1, 0]
      axes2 = the (Box MultisetBit (Fin 2)) (setBox (FS FZ) OneBit (singletonBox FZ OneBit))
      st    = the (Box BoxInt (Space 2)) (unitStencilBox (unitSpace {n = 2}) axes2)
      ae    = setMirroredEdge negWeight b a (MkBoxInt 7) BoxLeaf
      sq    = ae .*. ae
      sp    = shiftConvolveNested sq st
      dg    = diagEmbedNested (singletonBox a (MkBoxInt 5))
      da    = setMirroredEdge negWeight a a (MkBoxInt 5) (setMirroredEdge negWeight b a (MkBoxInt 7) BoxLeaf)
      daSt  = shiftConvolveNested da st
      daPar = partitionDiagOffNested da
  in (lookupNestedBox b a ae == MkBoxInt 7) &&
     (lookupNestedBox a b ae == MkBoxInt (-7)) &&
     (nestedNodeCount ae == 2) &&
     (traceNested ae == MkBoxInt 0) &&
     (transposeNested ae == negM ae) &&
     isAntisymNested ae &&
     (lookupNestedBox a b sq == MkBoxInt 49) &&
     (lookupNestedBox b a sq == MkBoxInt 49) &&
     (nestedNodeCount sq == 2) &&
     (transposeNested sq == sq) &&
     isSymNested sq &&
     (nestedNodeCount sp == 8) &&
     (lookupNestedBox b (the (Space 2) [2, 0]) sp == MkBoxInt 49) &&
     (traceNested dg == MkBoxInt 5) &&
     (lookupNestedBox a a da == MkBoxInt 5) &&
     (lookupNestedBox b a da == MkBoxInt 7) &&
     (lookupNestedBox a b da == MkBoxInt (-7)) &&
     (traceNested da == MkBoxInt 5) &&
     (nestedNodeCount da == 3) &&
     (transposeNested (transposeNested da) == da) &&
     ((da <.> da) == MkBoxInt 123) &&
     (fst daPar == dg) &&
     (snd daPar == ae) &&
     (fst daPar <+> snd daPar == da) &&
     (nestedNodeCount daSt == 12) &&
     (lookupNestedBox b b daSt == MkBoxInt 5) &&
     (lookupNestedBox b (the (Space 2) [2, 0]) daSt == MkBoxInt (-7)) &&
     (diagNested da == singletonBox a (MkBoxInt 5))

public export
checkNestedLinearAndPart : Bool
checkNestedLinearAndPart =
  let a     = the (Space 2) [0, 0]
      b     = the (Space 2) [1, 0]
      c     = the (Space 2) [0, 1]
      ae    = setMirroredEdge negWeight b a (MkBoxInt 7) BoxLeaf
      dg    = diagEmbedNested (singletonBox a (MkBoxInt 5))
      sy    = dg <+> setMirroredEdge id b a (MkBoxInt 3) BoxLeaf
      syA   = sy .*. ae
      pB    = addAtKeyBox b (MkBoxInt 2) (singletonBox a (MkBoxInt 1))
      sB    = singletonBox a (MkBoxInt 1)
      bx    = singletonBox b (MkBoxInt 4)
      hm    = scalarKeyRecBox 3
      pPart = partitionBox (== a) pB
  in (lookupNestedBox b a syA == MkBoxInt 21) &&
     (lookupNestedBox a b syA == MkBoxInt (-21)) &&
     isAntisymNested syA &&
     ((scaleM (MkBoxInt 2) sy <.> sy) == MkBoxInt 86) &&
     (subM sy sy == zeroM) &&
     (addM bx (negM bx) == zeroM) &&
     ((bx <.> bx) == MkBoxInt 16) &&
     ((hm <.> hm) == MkBoxInt 9) &&
     (subM (addM hm hm) hm == hm) &&
     ((sy <.> singletonNestedBox c a (MkBoxInt 1)) == MkBoxInt 0) &&
     (fst pPart == sB) &&
     (maskOutBox sB pB == snd pPart) &&
     (maskByBox pB sB == sB) &&
     (supportBox pB == setBox b (MkBoxInt 1) sB) &&
     disjointBox sB bx &&
     not (disjointBox pB bx) &&
     (filterNestedBox (\r, col => r == b && col == a) sy == singletonNestedBox b a (MkBoxInt 3)) &&
     (fromSeqBox {n = 2} [MkBoxInt 3, MkBoxInt (-1)] == fromListBox [(FZ, MkBoxInt 3), (FS FZ, MkBoxInt (-1))]) &&
     (balancedDipoleRecBox hm hm == emptyRecBox) &&
     (fst (partitionRecBox (== hm) (balancedDipoleRecBox hm emptyRecBox)) == wrapRecBox hm)

public export
checkNestedCaretAndDihedron : Bool
checkNestedCaretAndDihedron =
  let k1    = polyX
      k2    = wrapRecBox (scalarKeyRecBox 2)
      vP    = polyX
      vM    = scaleChildrenRecBox (-1) vP
      lcNu  = caretNestedRecBox (wrapRecBox (polyX + polyX)) (wrapRecBox (polyX - polyX))
      lcTm  = caretNestedRecBox (wrapRecBox (3 * polyX)) (wrapRecBox polyX)
      f0    = the (Fin 2) FZ
      f1    = the (Fin 2) (FS FZ)
      m2    = the (Box (Box BoxInt (Fin 2)) (Fin 2))
                (fromListNestedBox [(f0, f0, 3), (f0, f1, 2), (f1, f0, -5), (f1, f1, 7)])
      m2Off = snd (partitionDiagOffNested m2)
      m2Sq  = composeNested m2Off m2Off
  in (k1 >< k2 /= k2 >< k1) &&
     (vP * vM == 1) &&
     (fst lcNu == 1) &&
     (snd lcNu == emptyRecBox) &&
     (fst lcTm == emptyRecBox) &&
     (snd lcTm == wrapRecBox (3 * polyX * polyX)) &&
     (det m2 == MkBoxInt 31) &&
     (detOn (setBox a OneBit (singletonBox b OneBit)) (diagEmbedNested (fromListBox [(a, MkBoxInt 3), (b, MkBoxInt 5)])) == MkBoxInt 15) &&
     (snd (partitionDiagOffNested m2Sq) == BoxLeaf)
  where
    a : Space 2
    a = [0, 0]
    b : Space 2
    b = [1, 0]

public export
0 prfBoxCoreNestedShiftAndPart : Wiki.BoxCoreSpec.checkNestedShiftAndPart = True
prfBoxCoreNestedShiftAndPart = Refl

public export
0 prfBoxCoreNestedLinearAndPart : Wiki.BoxCoreSpec.checkNestedLinearAndPart = True
prfBoxCoreNestedLinearAndPart = Refl

public export
0 prfBoxCoreNestedCaretAndDihedron : Wiki.BoxCoreSpec.checkNestedCaretAndDihedron = True
prfBoxCoreNestedCaretAndDihedron = Refl

public export
0 prfBoxCoreConsolidatedAlgebra :
  (let axM = FinScBox.Box.setBox (FinScBox.RecBox.scalarKeyRecBox 2) OneBit
               (FinScBox.Box.singletonBox (FinScBox.RecBox.scalarKeyRecBox 1) OneBit)
       uM  = the (Box BoxInt (RecBox BoxInt)) (FinScBox.Box.unitStencilBox id axM)
       ch  = FinScBox.Views.splitChannels FinScBox.BlackRedZoom.sampleUnitPairRecBox
       out = FinScBox.RecBox.outerRecBox (FinScBox.RecBox.scalarKeyRecBox 2) (FinScBox.RecBox.scalarKeyRecBox 3)
   in (FinScBox.Box.totalMassBox uM == MkBoxInt 4) &&
      FinScBox.Views.disjointDualSupports ch &&
      (FinScBox.Views.interactChannels ch == FinScBox.BlackRedZoom.sampleUnitPairRecBox) &&
      (FinScBox.RecBox.totalMassRecBox out == MkBoxInt 6)) = True
prfBoxCoreConsolidatedAlgebra = Refl

public export
runPaceCycle : Nat -> BoxInt -> BoxInt -> BoxInt -> (Nat, Nat, BoxInt)
runPaceCycle = paceStreamSteps

public export
0 prfBoxCorePaceStreamLaws :
  (paceStreamStep 7 0 (MkBoxInt 0) == (StreamYield (), MkBoxInt 0) &&
   paceStreamStep 0 99 (MkBoxInt 5) == (StreamYield (), MkBoxInt 0) &&
   fst (paceStreamStep 2 3 (MkBoxInt 0)) == StreamSkip &&
   runPaceCycle 5 2 3 (MkBoxInt 0) == (2, 3, MkBoxInt 0) &&
   runPaceCycle 5 3 2 (MkBoxInt 0) == (3, 2, MkBoxInt 0) &&
   runPaceCycle 8 7 1 (MkBoxInt 0) == (7, 1, MkBoxInt 0) &&
   paceStreamStep 4 0 (MkBoxInt (-9)) == (StreamYield (), MkBoxInt 0)) = True
prfBoxCorePaceStreamLaws = Refl

public export
0 prfBoxCoreGohSpreadPolyAlgebra :
  (let z2   = FinScBox.SpreadPoly.spreadZ 2
       z4   = FinScBox.SpreadPoly.spreadZ 4
       psi4 = FinScBox.SpreadPoly.divExactPoly z4 z2
       px   = FinScBox.SpreadPoly.polyX
       px2  = FinScBox.RecBox.wrapRecBox (FinScBox.RecBox.scalarKeyRecBox 2)
   in (psi4 == (px - 2) * (px - 2)) &&
      (FinScBox.SpreadPoly.gohPsiFactor 2 == 4 - px) &&
      (z2 * psi4 == z4) &&
      (FinScBox.SpreadPoly.evalPolyAt z2 z2 == z4) &&
      (FinScBox.RecBox.caretRecBox z2 px2 == 4 * px2 - px2 * px2)) = True
prfBoxCoreGohSpreadPolyAlgebra = Refl

public export
0 prfRecBoxSupportIdempotent :
  let z2 : RecBox BoxInt
      z2 = FinScBox.SpreadPoly.spreadZ 2
      s2 : RecBox BoxInt
      s2 = FinScBox.RecBox.castSupportRecBox z2
      px = FinScBox.SpreadPoly.polyX
  in ((the (RecBox BoxInt) (FinScBox.RecBox.castSupportRecBox (the (RecBox BoxInt) FinScBox.RecBox.emptyRecBox)) ==
         FinScBox.RecBox.emptyRecBox) &&
      (FinScBox.RecBox.castSupportRecBox s2 == s2) &&
      (FinScBox.RecBox.castSupportRecBox (FinScBox.RecBox.negateRecBox z2) == s2) &&
      (the (RecBox BoxInt) (FinScBox.RecBox.castSupportRecBox (3 * px - 5 * px * px)) ==
         FinScBox.RecBox.castSupportRecBox (px + px * px))) = True
prfRecBoxSupportIdempotent = Refl

public export
0 prfStreamPeelWorkLaws :
  (let k1  = FinScBox.RecBox.scalarKeyRecBox 1
       nk1 = FinScBox.RecBox.negateRecBox k1
       smp = FinScBox.BlackRedZoom.sampleUnitPairRecBox
   in (FinScBox.Views.streamPeelWorkRecBox (the (RecBox BoxInt) FinScBox.RecBox.emptyRecBox) ==
         FinScBox.Views.mkStreamWorkReport 0 0 0) &&
      (FinScBox.Views.fastPeelWorkRecBox smp ==
         FinScBox.Views.swWorkSteps (FinScBox.Views.streamPeelWorkRecBox smp)) &&
      (snd (FinScBox.Views.streamMergeWorkRecBox k1 nk1) ==
         FinScBox.Views.mkStreamWorkReport 2 1 0)) = True
prfStreamPeelWorkLaws = Refl

public export
0 prfCarrierBitsAndQuadraticMonoid :
  (let sbPos  = FinScBox.RecBox.singletonRecBox FinScBox.RecBox.emptyRecBox PosBit
       sbNeg  = FinScBox.RecBox.singletonRecBox FinScBox.RecBox.emptyRecBox NegBit
       mbOne  = FinScBox.RecBox.singletonRecBox FinScBox.RecBox.emptyRecBox OneBit
       z2     = FinScBox.SpreadPoly.spreadZ 2
       mbRel  = the (RecBox MultisetBit) (FinScBox.RecBox.castSupportRecBox z2)
       g7     = FinScBox.QuadraticExchange.pythGeneratorTriple (MkBoxInt 7)
       a      = (ZeroZ, ZeroZ)
       b      = (PosZ 0, ZeroZ)
       mDa    = FinScBox.Box.setMirroredEdge FinScBox.Interfaces.negWeight a a (MkBoxInt 6)
                  (FinScBox.Box.setMirroredEdge FinScBox.Interfaces.negWeight b a (MkBoxInt 8) BoxLeaf)
       mOff   = FinScBox.Box.offDiagNested mDa
       mClp   = FinScBox.Box.mapPruneNestedBox
                  (\w => if w == MkBoxInt 6 then MkBoxInt 0 else w) mDa
       v3     = the (Space 3) [3, -2, 1]
   in ((sbPos <+> sbNeg) == FinScBox.RecBox.emptyRecBox) &&
      (snd (FinScBox.Views.streamMergeWorkRecBox sbPos sbNeg) == FinScBox.Views.mkStreamWorkReport 2 1 0) &&
      ((mbOne <+> mbOne) == FinScBox.RecBox.emptyRecBox) &&
      (FinScBox.RecBox.castSupportRecBox mbRel == the (RecBox BoxInt) (FinScBox.RecBox.castSupportRecBox z2)) &&
      (FinScBox.Views.fastPeelWorkRecBox mbRel == FinScBox.Views.swWorkSteps (FinScBox.Views.streamPeelWorkRecBox mbRel)) &&
      ((neutral <+> g7) == FinScBox.QuadraticExchange.pythPowerTriple 1 (MkBoxInt 7)) &&
      ((g7 <+> g7) == FinScBox.QuadraticExchange.pythPowerTriple 2 (MkBoxInt 7)) &&
      FinScBox.Box.isAntisymNested mOff &&
      (mClp == mOff) &&
      (FinScBox.Box.lookupNestedBox a b mOff == MkBoxInt (-8)) &&
      ((FinScBox.Interfaces.combine v3 (FinScBox.Interfaces.inverse v3)) == FinScBox.Interfaces.origin {k = Space 3}) &&
      (FinScBox.Interfaces.indexSpace (FS FZ) (FinScBox.Interfaces.unitSpace {n = 3} (FS FZ)) == PosZ 0)) = True
prfCarrierBitsAndQuadraticMonoid = Refl

public export
0 prfSpaceGroupLawsExported : (a, b, c : Space 3) ->
  ( addSpace a (addSpace b c) = addSpace (addSpace a b) c
  , addSpace a (negSpace a) = zeroSpace 3 )
prfSpaceGroupLawsExported a b c = (addSpaceAssoc a b c, addSpaceInvLaw a)

public export
0 prfSterlingBoxCompliance :
  (let k1  = FinScBox.RecBox.scalarKeyRecBox 1
       nk1 = FinScBox.RecBox.negateRecBox k1
       smp = FinScBox.BlackRedZoom.sampleUnitPairRecBox
       mOk = FinScBox.Box.setMirroredEdge id (the Nat 2) (the Nat 1) (MkBoxInt 5) BoxLeaf
       mBd = the (Box (Box BoxInt Nat) Nat)
               (FinScBox.Box.singletonBox (the Nat 2)
                  (BoxNode 1 BoxLeaf (the Nat 1) (MkBoxInt 0) BoxLeaf))
       g7  = FinScBox.QuadraticExchange.pythGeneratorTriple (MkBoxInt 7)
       tBd = MkQuadraticTriple 1 2 3
       dc  = FinScBox.Views.splitChannels smp
   in FinScBox.Box.isCanonicalNestedBox mOk &&
      not (FinScBox.Box.isCanonicalNestedBox mBd) &&
      FinScBox.QuadraticExchange.isQuadraticTriple g7 &&
      not (FinScBox.QuadraticExchange.isQuadraticTriple tBd) &&
      (FinScBox.Views.viewAsAntiBox k1 == FinScBox.Views.viewAsAntiBox k1) &&
      (dc == dc) &&
      FinScBox.Views.isCanonicalDualChannels dc &&
      (FinScBox.RecBox.collectSupportStats
         (FinScBox.RecBox.singletonRecBox FinScBox.RecBox.emptyRecBox (MkBoxInt 3))
       == FinScBox.RecBox.mkSupportStats 1 3 0)) = True
prfSterlingBoxCompliance = Refl
```

---

## 9. Streaming Peel-Work Ordering, Codec Parity & `BlackRedZoom` Invertibility

Domain-free canonical multisets of increasing complexity (`[] < unitPair < triadA < denseTriad`, where `triadA = {1:2, 2:2, 3:-1}`, `triadB = {1:2, 2:-1, 3:-1}`, `denseTriad = 10 * triadA`) verify strict streaming peel-work monotonicity, exact `Show == renderRecBox == decodeCanonicalRecBox` codec round-tripping, complete `[M, -M] -> []` stream-merge annihilation, and exact `zoomSpace` / `zoomTime` invertibility:

```idris
public export
boxTriadA : RecBox BoxInt
boxTriadA =
  setRecBox (scalarKeyRecBox 3) (MkBoxInt (-1))
    $ setRecBox (scalarKeyRecBox 2) (MkBoxInt 2)
    $ singletonRecBox (scalarKeyRecBox 1) (MkBoxInt 2)

public export
boxTriadB : RecBox BoxInt
boxTriadB =
  setRecBox (scalarKeyRecBox 3) (MkBoxInt (-1))
    $ setRecBox (scalarKeyRecBox 2) (MkBoxInt (-1))
    $ singletonRecBox (scalarKeyRecBox 1) (MkBoxInt 2)

public export
boxDenseTriad : RecBox BoxInt
boxDenseTriad = scaleRecBox (MkBoxInt 10) boxTriadA

public export
checkBoxCodecAndZoomSuite : Bool
checkBoxCodecAndZoomSuite =
  let presets : List (String, (RecBox BoxInt))
      presets = [ ("[]", emptyRecBox)
                , ("{{[]:[-1]}:[-1], {[]:[1]}:[1]}", sampleUnitPairRecBox)
                , ("{{[]:[1]}:[2], {[]:[2]}:[2], {[]:[3]}:[-1]}", boxTriadA)
                , ("{{[]:[1]}:[2], {[]:[2]}:[-1], {[]:[3]}:[-1]}", boxTriadB)
                , ("{{[]:[1]}:[20], {[]:[2]}:[20], {[]:[3]}:[-10]}", boxDenseTriad)
                , ("{[]:[10000000000000000000000000000000000000005]}", scalarKeyRecBox 10000000000000000000000000000000000000005)
                ]
      codecOk =
        all (\(txt, m) =>
               show m == renderRecBox m &&
               renderRecBox m == txt &&
               (case decodeCanonicalRecBox (show m) of
                  Just (Element m' _) => m' == m
                  Nothing             => False))
            presets
      wVac   = swWorkSteps (streamPeelWorkRecBox (the (RecBox BoxInt) emptyRecBox))
      wPair  = swWorkSteps (streamPeelWorkRecBox sampleUnitPairRecBox)
      wTri   = swWorkSteps (streamPeelWorkRecBox boxTriadA)
      wDense = swWorkSteps (streamPeelWorkRecBox boxDenseTriad)
      workOk = (wVac == 0) && (wVac < wPair) && (wPair < wTri) && (wTri < wDense) &&
               (fastPeelWorkRecBox boxTriadA == wTri)
      annih      = snd (streamMergeWorkRecBox sampleUnitPairRecBox (-sampleUnitPairRecBox))
      annihOk    = swResidualL1 annih == 0 && swAnnihilations annih == 2
      shiftZero  = blackShift 1 + redShift 1
      zoomOk     =
        (zoomTime (redShift 1) (zoomTime (blackShift 1) sampleUnitPairRecBox) == sampleUnitPairRecBox) &&
        (zoomTime shiftZero sampleUnitPairRecBox == sampleUnitPairRecBox) &&
        (zoomSpace (redShift 1) (zoomSpace (blackShift 1) boxTriadA) == boxTriadA) &&
        (zoomSpace shiftZero boxTriadA == boxTriadA)
  in codecOk && workOk && annihOk && zoomOk

public export
0 prfBoxTriadFastPeelMatchesStream :
  FinScBox.Views.fastPeelWorkRecBox Wiki.BoxCoreSpec.boxTriadA
  = FinScBox.Views.swWorkSteps (FinScBox.Views.streamPeelWorkRecBox Wiki.BoxCoreSpec.boxTriadA)
prfBoxTriadFastPeelMatchesStream = Refl
```
