# Sterling Definitions in `FinSc-Box`

`FinSc-Box` is the **Layer 1** algebraic core of the stack: a domain-free Idris 2 library providing balanced signed/ternary/parity multiplicity weights (`BoxInt`, `SignedBit`, `MultisetBit`), coordinate-indexed height-cached AVL containers (`Box v k` supporting arbitrary parent-child nesting `Box (Box v b) a`), recursive hereditary multisets (`RecBox c` and `RecBox BoxInt`), integer polynumbers (`PolyNumber`), conservative quadratic triples (`QuadraticTriple`), and streaming peel-work views (`AntiBoxView`, `DualChannelView`).

Following Norman J. Wildberger's standard in *Rebuilding Pure Mathematics*, a mathematical definition is **sterling** when every candidate object supplies:
1. **Recognition** — an explicit terminating procedure deciding whether a finite expression is a legitimate representative (for example, AVL balance, strict BST key order, zero-pruning, or half-storage bounds), and
2. **Equality** — an explicit terminating procedure (`Eq`) deciding whether two admissible expressions represent the same mathematical object (independent of insertion history or internal tree rotation).

```idris
module Wiki.BoxSterlingSpec

import FinScBox

%default total
```

## Sterling Definition Audit Table (`FinSc-Box`)

| Type                                                  | Module & Definition                                                            | Sterling?              | Recognition, Equality & Rationale                                                                                                                                                                                                                                                                                                                                      |
| :---------------------------------------------------- | :----------------------------------------------------------------------------- | :--------------------- | :--------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `BoxInt`[Wiki](../../../FinSc-Box/srcFinScBox/BoxInt) | `FinScBox.BoxInt` — `record BoxInt (value : Integer)`                          | **Yes**                | Every `Integer` is valid (`True`); `Eq BoxInt` compares `value` directly.                                                                                                                                                                                                                                                                                              |
| `SignedBit`                                           | `FinScBox.Interfaces` — `ZeroBit \| PosBit \| NegBit`                          | **Yes**                | Finite 3-constructor inductive type; structural `Eq SignedBit`.                                                                                                                                                                                                                                                                                                        |
| `MultisetBit`                                         | `FinScBox.Interfaces` — `EmptyBit \| OneBit`                                   | **Yes**                | Finite 2-constructor inductive type ($\mathbb{Z}_2$ support); structural `Eq MultisetBit`.                                                                                                                                                                                                                                                                             |
| `SignedCoord`                                         | `FinScBox.Coord` — `ZeroZ \| PosZ Nat \| NegZ Nat`                        | **Yes**                | Canonical unique zero (`ZeroZ`); structural `Eq SignedCoord`.                                                                                                                                                                                                                                                                                                          |
| `Space n`                                             | `FinScBox.Coord` — `Nil \| (::) SignedCoord (Space n)`                    | **Yes**                | Length-indexed vector of `SignedCoord`; componentwise `Eq (Space n)`.                                                                                                                                                                                                                                                                                                  |
| `Box v k` (including nested `Box (Box v b) a`)        | `FinScBox.Box` / `FinScBox.NestedBox` — `BoxLeaf \| BoxNode Nat (Box v k) k v (Box v k)` | **Yes**                | **Recognition:** `isCanonicalBox` / `isCanonicalBoxBy` (`checkBoxEntryBoundsBy` for non-zero payloads, exact height cache, AVL balance, strict key order) + recursive `isCanonicalNestedBox` + polymorphic `recognizeBy` / `toSubsetBy`. **Equality:** `structuralBoxTreeEqual` (`BoxZipper` in-order scan ignoring tree shape, recursively for nested `ZeroGroup v`). |
| `BoxZipper v k`                                       | `FinScBox.Box` — `BZNil \| BZCons k v (Box v k) (BoxZipper v k)`               | **Yes**                | Unboxed left-spine stack; structural `(Eq k, Eq v) => Eq (BoxZipper v k)`.                                                                                                                                                                                                                                                                                             |
| `RecBox c` (`RecBox BoxInt`)                          | `FinScBox.RecBox` — `MkRecBox (Box c (RecBox c))`                              | **Yes**                | **Recognition:** `isCanonicalRecBox` / `recognizeCanonicalRecBox`, plus `recognizeRecBoxText` for bracket syntax. **Equality:** recursive depth-bounded `compareRecBox`.                                                                                                                                                                                            |
| `PolyNumber`                                          | `FinScBox.PolyNumber` — alias for `Box BoxInt Nat` (`sum c_d x^d`)          | **Yes**                | **Recognition:** `isPolyNumber = isCanonicalBox` / `recognizePolyNumber` / `toPolyNumber` (non-negative `Nat` degrees guaranteed by type). **Equality:** inherited canonical `Eq (Box BoxInt Nat)`.                                                                                                                                                           |
| `SupportStats`                                          | `FinScBox.RecBox` — `Box BoxInt (Fin 3)` (`0 = nnz`, `1 = mass`, `2 = maxDeg`) | **Yes**                | Canonical `Fin 3`-indexed `Box`; inherits `Eq`, `Ord`, `Show`, `Semigroup`, `Monoid`. |
| `AntiBoxView c`                                       | `FinScBox.Views` — `EmptyVacuum \| PopBlackBox \| PopRedBox`                   | **Yes**                | Tagged view over `RecBox c`; `MultisetWeight c => Eq (AntiBoxView c)`.                                                                                                                                                                                                                                                                 |
| `DualChannelView c`                                   | `FinScBox.Views` — `Box (RecBox c) SignedBit`                          | **Yes**                | **Recognition:** `isCanonicalDualChannels` (canonical + absent `ZeroBit` + `disjointDualSupports`). **Equality:** derived from `Box` (`Eq (DualChannelView c)`).                                                                                                                                                                      |
| `StreamWorkReport`                                      | `FinScBox.Views` — `Box BoxInt (Fin 3)` (`0 = nnz/steps`, `1 = annih`, `2 = resL1`) | **Yes**                | Canonical `Fin 3`-indexed `Box`; inherits `Eq`, `Ord`, `Show`, `Semigroup`, `Monoid`. |
| `PureObservation uIn out`                             | `FinScBox.Views` — linear `1 uOut` witness with `0 same : uOut = uIn`          | **No (Linear Handle)** | QTT `1` linear non-interference wrapper (`observePure`) certifying read-only inspection without `Control.App`; equality applies to `val : out`. |
| `QuadraticPairResult`                                 | `FinScBox.QuadraticExchange` — `(BoxInt, BoxInt, BoxInt)` tuple alias           | **Yes**                | Triple of `BoxInt` values; inherits tuple `Eq`, `Ord`, and `Show`.                                                                                                                                                                                                                                                                     |
| `QuadraticTriple`                                     | `FinScBox.QuadraticExchange` — `(qtA, qtB, qtR : BoxInt)`                      | **Yes**                | **Recognition:** `isQuadraticTriple` (`qtR > 0 && qtA^2 + qtB^2 == qtR^2`). **Equality:** componentwise `Eq QuadraticTriple`.                                                                                                                                                                                                          |

## Compile-Time `QTT 0` Sterling Verification

The checks below run during typechecking (`QTT 0`) and confirm recognition, tree-shape independence of `Eq (Box v k)`, rejection of ill-formed nested `Box`es and non-Pythagorean triples:

```idris
public export
0 prfBoxSterlingSuite :
  (let bOrder1 : Box BoxInt Nat
       bOrder1 = setBox 2 5 (setBox 1 3 (setBox 3 7 BoxLeaf))
       bOrder2 : Box BoxInt Nat
       bOrder2 = setBox 3 7 (setBox 1 3 (setBox 2 5 BoxLeaf))
       mGood   = setMirroredEdge negWeight (the Nat 3) 1 (MkBoxInt 9) BoxLeaf
       mBad    = the (Box (Box BoxInt Nat) Nat)
                   (singletonBox (the Nat 3) (BoxNode 1 BoxLeaf (the Nat 1) (MkBoxInt 0) BoxLeaf))
       qtGood  = pythGeneratorTriple 7
       qtBad   = MkQuadraticTriple 2 3 4
       smp     = sampleUnitPairRecBox
       dc      = splitChannels smp
       pOk     = 2 + 3 * polyX
       pBad    = BoxNode 1 BoxLeaf (the Nat 1) (MkBoxInt 0) BoxLeaf
   in (bOrder1 == bOrder2) &&
      isCanonicalBox bOrder1 &&
      isCanonicalNestedBox mGood &&
      not (isCanonicalNestedBox mBad) &&
      isQuadraticTriple qtGood &&
      not (isQuadraticTriple qtBad) &&
      isJust (toSubsetBy isQuadraticTriple qtGood) &&
      isNothing (toSubsetBy isQuadraticTriple qtBad) &&
      isCanonicalRecBox smp &&
      isPolyNumber pOk &&
      not (isPolyNumber pBad) &&
      isJust (toPolyNumber pOk) &&
      isNothing (toPolyNumber pBad) &&
      isCanonicalDualChannels dc &&
      (interactChannels dc == smp) &&
      (scaleM (MkBoxInt 2) dc == splitChannels (scaleM (MkBoxInt 2) smp)) &&
      ((dc <.> dc) == MkBoxInt 2) &&
      (peelQuantum PosBit == Just (Left ZeroBit)) &&
      (peelQuantum OneBit == Just (Left EmptyBit)) &&
      (viewAsAntiBox smp == viewAsAntiBox smp) &&
      (case observePure totalMassRecBox smp of MkPureObs _ v _ => v == totalMassRecBox smp) &&
      (pushLeftBox bOrder1 BZNil == pushLeftBox bOrder1 BZNil)) = True
prfBoxSterlingSuite = Refl
```
