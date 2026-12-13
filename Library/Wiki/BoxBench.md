```idris

module Wiki.BoxBench

import Data.List
import System.Clock
import FinScBox

%default total

--------------------------------------------------------------------------------
-- MONOTONIC NANOSECOND BENCHMARK HARNESS FOR `Box` / NESTED `Box` & `RecBox`
--------------------------------------------------------------------------------

elapsedUs : Clock Monotonic -> Clock Monotonic -> Integer
elapsedUs t0 t1 =
  let d = timeDifference t1 t0
  in seconds d * 1000000 + nanoseconds d `div` 1000

formatMs : Integer -> String
formatMs us =
  let ms = us `div` 1000
      fr = (us `mod` 1000) `div` 10
      pad = if fr < 10 then "0" else ""
  in renderInteger ms ++ "." ++ pad ++ renderInteger fr ++ " ms"

covering
benchOp : String -> Nat -> (() -> BoxInt) -> IO ()
benchOp label iters fn = do
  let sink0 = fn ()
  t0 <- clockTime Monotonic
  let acc = loop iters sink0
  t1 <- clockTime Monotonic
  let us = elapsedUs t0 t1
      perIter = if iters == 0 then 0 else us `div` cast iters
  putStrLn ("  " ++ label ++ " | total=" ++ formatMs us ++
            " (" ++ show iters ++ "x, " ++ renderInteger perIter ++ " us/iter, chk=" ++ show acc ++ ")")
  where
    loop : Nat -> BoxInt -> BoxInt
    loop Z     s = s
    loop (S k) s = loop k (s + fn ())

--------------------------------------------------------------------------------
-- DETERMINISTIC BENCHMARK FIXTURES (DOMAIN-FREE)
--------------------------------------------------------------------------------

natCoord : Nat -> SignedCoord
natCoord Z     = ZeroZ
natCoord (S k) = PosZ k

mkSiteRecBox2 : SignedCoord -> SignedCoord -> RecBox BoxInt
mkSiteRecBox2 x y =
  let a0 = scalarKeyRecBox 1
      a1 = scalarKeyRecBox 2
  in setRecBox a1 (cast y) (singletonRecBox a0 (cast x))

mkGridPure2 : Nat -> Nat -> Box BoxInt (RecBox BoxInt)
mkGridPure2 w h = goW w BoxLeaf
  where
    goH : Nat -> SignedCoord -> Nat -> Box BoxInt (RecBox BoxInt) -> Box BoxInt (RecBox BoxInt)
    goH _ _ Z     acc = acc
    goH xn x (S y) acc =
      let yy   = natCoord y
          wVal = MkBoxInt (cast xn + cast y + 1)
      in goH xn x y (setBox (mkSiteRecBox2 x yy) wVal acc)

    goW : Nat -> Box BoxInt (RecBox BoxInt) -> Box BoxInt (RecBox BoxInt)
    goW Z     acc = acc
    goW (S x) acc = goW x (goH x (natCoord x) h acc)

mkGridSpace2 : Nat -> Nat -> Box BoxInt (Space 2)
mkGridSpace2 w h = goW w BoxLeaf
  where
    goH : Nat -> SignedCoord -> Nat -> Box BoxInt (Space 2) -> Box BoxInt (Space 2)
    goH _ _ Z     acc = acc
    goH xn x (S y) acc =
      let yy   = natCoord y
          wVal = MkBoxInt (cast xn + cast y + 1)
      in goH xn x y (setBox [x, yy] wVal acc)

    goW : Nat -> Box BoxInt (Space 2) -> Box BoxInt (Space 2)
    goW Z     acc = acc
    goW (S x) acc = goW x (goH x (natCoord x) h acc)

mkSymLatticeSpace2 : Nat -> Nat -> Box (Box BoxInt (Space 2)) (Space 2)
mkSymLatticeSpace2 w h = goW w BoxLeaf
  where
    goH : Nat -> SignedCoord -> Nat -> Box (Box BoxInt (Space 2)) (Space 2) -> Box (Box BoxInt (Space 2)) (Space 2)
    goH _ _ Z     acc = acc
    goH xn x (S y) acc =
      let yy = natCoord y
          p0 = the (Space 2) [x, yy]
          px = the (Space 2) [x + 1, yy]
          py = the (Space 2) [x, yy + 1]
          v  = MkBoxInt ((cast xn + cast y + 3) * 100)
      in goH xn x y (setMirroredEdge id p0 py v (setMirroredEdge id p0 px v (setMirroredEdge id p0 p0 (v * 2) acc)))

    goW : Nat -> Box (Box BoxInt (Space 2)) (Space 2) -> Box (Box BoxInt (Space 2)) (Space 2)
    goW Z     acc = acc
    goW (S x) acc = goW x (goH x (natCoord x) h acc)

mkSymLatticePure2 : Nat -> Nat -> Box (Box BoxInt (RecBox BoxInt)) (RecBox BoxInt)
mkSymLatticePure2 w h = goW w BoxLeaf
  where
    goH : Nat -> SignedCoord -> Nat -> Box (Box BoxInt (RecBox BoxInt)) (RecBox BoxInt) -> Box (Box BoxInt (RecBox BoxInt)) (RecBox BoxInt)
    goH _ _ Z     acc = acc
    goH xn x (S y) acc =
      let yy = natCoord y
          p0 = mkSiteRecBox2 x yy
          px = mkSiteRecBox2 (x + 1) yy
          py = mkSiteRecBox2 x (yy + 1)
          v  = MkBoxInt ((cast xn + cast y + 3) * 100)
      in goH xn x y (setMirroredEdge id p0 py v (setMirroredEdge id p0 px v (setMirroredEdge id p0 p0 (v * 2) acc)))

    goW : Nat -> Box (Box BoxInt (RecBox BoxInt)) (RecBox BoxInt) -> Box (Box BoxInt (RecBox BoxInt)) (RecBox BoxInt)
    goW Z     acc = acc
    goW (S x) acc = goW x (goH x (natCoord x) h acc)

mkSparseGeneralNat : Nat -> Box (Box BoxInt Nat) Nat
mkSparseGeneralNat n = go n BoxLeaf
  where
    go : Nat -> Box (Box BoxInt Nat) Nat -> Box (Box BoxInt Nat) Nat
    go Z     acc = acc
    go (S k) acc =
      let m1 = setNestedBox k k (MkBoxInt 2) acc
          m2 = setNestedBox k (S k) (MkBoxInt 1) m1
          m3 = setNestedBox (S k) k (MkBoxInt (-1)) m2
          m4 = setNestedBox k (k + 2) (MkBoxInt 3) m3
      in go k m4

stencilSpace2 : Box BoxInt (Space 2)
stencilSpace2 =
  unitStencilBox (unitSpace {n = 2})
    (setBox (FS FZ) OneBit (singletonBox (the (Fin 2) FZ) OneBit))

stencilPure2 : Box BoxInt (RecBox BoxInt)
stencilPure2 =
  unitStencilBox wrapRecBox
    (setBox (scalarKeyRecBox 2) OneBit (singletonBox (scalarKeyRecBox 1) OneBit))

--------------------------------------------------------------------------------
-- RUNNER
--------------------------------------------------------------------------------

export
covering
runBoxBenchmarks : IO ()
runBoxBenchmarks = do
  putStrLn "================================================================"
  putStrLn " FINSC-BOX MICROBENCHMARK SUITE (Nested Box & RecBox)   "
  putStrLn "================================================================"
  let bSpA   = mkGridSpace2 25 25              -- 625 entries (Space 2)
      bSpB   = mapBox (\p => combine p [3, 3]) bSpA
      bPmA   = mkGridPure2 20 20               -- 400 entries ((RecBox BoxInt))
      bPmB   = mapBox (\p => combine p (mkSiteRecBox2 3 3)) bPmA
      mSpSym = mkSymLatticeSpace2 15 15        -- nested symmetric Space 2
      mPmSym = mkSymLatticePure2 10 10         -- nested symmetric (RecBox BoxInt)
      mGen80 = mkSparseGeneralNat 80           -- 80x80 banded nested Box
      z12    = powNatNum (1 + 2 * polyX - polyX * polyX) 6
      hmBigA = foldBox setRecBox emptyRecBox bPmA
      hmBigB = setRecBox (mkSiteRecBox2 0 0) 999 hmBigA

  benchOp "1. Box build 25x25 (Space 2)           " 20  (\() => totalMassBox (mkGridSpace2 25 25))
  benchOp "2. Box build 20x20 ((RecBox BoxInt))      " 10  (\() => totalMassBox (mkGridPure2 20 20))
  benchOp "3. Box lookup 625x (Space 2)           " 50  (\() => foldBox (\k, _, acc => acc + lookupBox k bSpA) 0 bSpA)
  benchOp "4. Box lookup 400x ((RecBox BoxInt))      " 20  (\() => foldBox (\k, _, acc => acc + lookupBox k bPmA) 0 bPmA)
  benchOp "5. Box Eq (equal 625 Space 2)          " 50  (\() => if bSpA == bSpA then 1 else 0)
  benchOp "6. Box Eq (diff-1st 625 Space 2)       " 200 (\() => if bSpA == bSpB then 1 else 0)
  benchOp "7. Box unionBox (625+625 Space 2)      " 20  (\() => totalMassBox (unionBox bSpA bSpB))
  benchOp "8. Box unionBox (400+400 (RecBox BoxInt)) " 10  (\() => totalMassBox (unionBox bPmA bPmB))
  benchOp "9. Box hadamardBox (625 Space 2)       " 20  (\() => totalMassBox (hadamardBox bSpA bSpB))
  benchOp "10. Box scaleDivPrune (625 Space 2)    " 30  (\() => totalMassBox (scaleDivPruneBox 3 5 bSpA))
  benchOp "11. Box scaleDivPrune (400 RecBox)   " 15  (\() => totalMassBox (scaleDivPruneBox 3 5 bPmA))
  benchOp "12. Box filterBox (625 Space 2)        " 30  (\() => totalMassBox (filterBox (\_ => True) bSpA))
  benchOp "13. Nested shiftConvolve (Space 2)     " 10  (\() => totalMassBox (contractRNested (shiftConvolveNested mSpSym stencilSpace2)))
  benchOp "14. Nested shiftConvolve (RecBox)    " 5   (\() => totalMassBox (contractRNested (shiftConvolveNested mPmSym stencilPure2)))
  benchOp "15. Nested scaleDivPrune (Space 2)     " 20  (\() => totalMassBox (contractRNested (scaleDivPruneNested 32 100 mSpSym)))
  benchOp "16. Nested composeNested (80x80 Nat)   " 5   (\() => totalMassBox (contractRNested (composeNested mGen80 mGen80)))
  benchOp "17. RecBox compare (diff-1st 400-node) " 50  (\() => if hmBigA == hmBigB then 1 else 0)
  benchOp "18. RecBox mulRecBox (Z_12 * Z_12)     " 20  (\() => totalMassRecBox (z12 * z12))
  putStrLn "================================================================"
```