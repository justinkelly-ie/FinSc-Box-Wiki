# FinSc-Box QuickCheck Property Specification

This literate specification tests invariants of **FinSc-Box** across hundreds of pseudo-randomly
generated scalars, coordinates, and hereditary multisets.

```idris
module Wiki.BoxPropertySpec

import QuickCheck
import FinScBox

%default total
```

## 1. QuickCheck Invariants

### Property 1: BoxInt Ring Inverse Cancellation
For any integer scalar $a$, $a + (-a) \equiv 0$:

```idris
public export
prop_boxIntNegCancel : Integer -> Bool
prop_boxIntNegCancel a =
  let b = MkBoxInt a
  in (b + negate b) == MkBoxInt 0
```

### Property 2: Conservative Quadratic Exchange Invariants
For any state `(pA, pB, u)` and derived generator $m = 2 + |p_A + p_B| \ge 2$, `exchangeQuadratic` conserves the linear sum `pA + pB` identically and monotonically bounds `2 * (pA^2 + pB^2) + u^2`:

```idris
public export
prop_quadraticExchangeConserves : Integer -> Integer -> Integer -> Bool
prop_quadraticExchangeConserves pA pB u =
  let pAB = MkBoxInt pA
      pBB = MkBoxInt pB
      uB  = MkBoxInt u
      m            = 2 + abs (pAB + pBB)
      (vA, vB, vU) = exchangeQuadratic m pAB pBB uB
      q0           = 2 * (pAB * pAB + pBB * pBB) + uB * uB
      q1           = 2 * (vA * vA + vB * vB) + vU * vU
  in (vA + vB == pAB + pBB) && (q1 <= q0)
```

### Property 3: Canonical Multiset Codec Parity & Round-Trip
For any signed scalar Laurent shift $n$, `renderRecBox` matches `Show` verbatim, passes the total `Dec` text recognizer, and parses back to the identical canonical `(RecBox BoxInt)`:

```idris
public export
prop_codecScalarRoundTrip : Integer -> Bool
prop_codecScalarRoundTrip n =
  let m   = scalarKeyRecBox (cast n)
      txt = renderRecBox m
  in (txt == show m) &&
     isValidRecBoxText txt &&
     (case parseRecBox txt of
        Just m' => m' == m
        Nothing => False)
```

### Property 4: Black/Red Structural Shift Round-Trip
For bounded Black/Red shifts $k \bmod 5$, opposite shifts annihilate to `[]` and both `shiftKeysRecBox` and `shiftDepthRecBox` invert cleanly back to `sampleUnitPairRecBox`:

```idris
public export
mod5 : Nat -> Nat
mod5 (S (S (S (S (S k))))) = mod5 k
mod5 r                     = r

public export
prop_blackRedShiftRoundTrip : Nat -> Bool
prop_blackRedShiftRoundTrip n =
  let k = mod5 n
  in (unionRecBox (blackShift k) (redShift k) == emptyRecBox) &&
     (shiftKeysRecBox  (redShift k) (shiftKeysRecBox  (blackShift k) sampleUnitPairRecBox) == sampleUnitPairRecBox) &&
     (shiftDepthRecBox (redShift k) (shiftDepthRecBox (blackShift k) sampleUnitPairRecBox) == sampleUnitPairRecBox)
```

### Property 5: `PolyNumber` Division & Evaluation Homomorphism
For any integers $a, b$, the `PolyNumber` $P(x) = (x - a)(x - b)$ passes `isPolyNumber`, divides cleanly by $(x - a)$ via `divExactPoly`, and evaluates to $(q - a)(q - b)$ at any $q$:

```idris
public export
prop_polyNumberDivAndEval : Integer -> Integer -> Integer -> Bool
prop_polyNumberDivAndEval a b q =
  let px = polyX
      fa = px - fromInteger a
      fb = px - fromInteger b
      p  = fa * fb
      qb = MkBoxInt q
  in isPolyNumber p &&
     (divExactPoly p fa == fb) &&
     (evalPolyAt p qb == (qb - MkBoxInt a) * (qb - MkBoxInt b))
```

## 2. Dynamic Execution Suite

```idris
public export
auditBoxProperties : IO Bool
auditBoxProperties = do
  putStrLn "  [FinSc-Box-QuickCheck] Core Properties:"
  let r1 = qc prop_boxIntNegCancel
  let r2 = qc3 prop_quadraticExchangeConserves
  let r3 = qc prop_codecScalarRoundTrip
  let r4 = qc prop_blackRedShiftRoundTrip
  let r5 = qc3 prop_polyNumberDivAndEval
  let pass = (r1.pass == Just True) &&
             (r2.pass == Just True) &&
             (r3.pass == Just True) &&
             (r4.pass == Just True) &&
             (r5.pass == Just True)
  putStrLn ("  - NegCancel, QuadraticExchangeConserves, CodecRoundTrip, BlackRedShift, PolyNumberDivEval (100 tests each) -> pass=" ++ show pass)
  pure pass
```
