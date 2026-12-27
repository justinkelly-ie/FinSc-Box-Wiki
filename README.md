---
title: FinSc-Box-Wiki README
---

# FinSc-Box-Wiki

**Literate Idris 2 specifications, QuickCheck property tests, and `QTT 0` proofs for [`FinSc-Box`](../FinSc-Box).**

> **Overview Essays:** [Arc I.1 — The Power of Limits](https://justinkelly-ie.github.io/2026/12/19/the-power-of-limits-sterling-definitions-and-qtt.html) · [Arc I.2 — Everything Is a Box](https://justinkelly-ie.github.io/2026/12/19/everything-is-a-box-hereditary-multisets-and-polynumbers.html) · [Wiki & Proof Index](https://justinkelly-ie.github.io/wiki/)

## Pages

- [`BoxSterlingSpec.md`](Library/Wiki/BoxSterlingSpec.md) — Overview of `FinSc-Box` and full Sterling Definition Audit (Recognition + Equality across every `data`/`record` type).
- [`BoxCoreSpec.md`](Library/Wiki/BoxCoreSpec.md) — Compile-time `QTT 0 Refl` verification of hereditary multisets, nested `Box (Box v b) a` algebra, `QuadraticExchange`, codec, `GohBound`, and `paceStreamStep`.
- [`BoxPropertySpec.md`](Library/Wiki/BoxPropertySpec.md) — QuickCheck property suite over `BoxInt` cancellation, quadratic exchange conservation, codec round-trips, Black/Red zoom laws, and spread polynumbers.
- [`BoxBench.md`](Library/Wiki/BoxBench.md) — Monotonic microbenchmark suite (`--bench`) covering flat/nested `Box` and `RecBox` hot paths.

## Building & Running

```bash
cd FinSc-Box-Wiki
idris2 --build finsc-box-wiki.ipkg
./build/exec/finsc-box-wiki           # Full QTT 0 + QuickCheck suite
./build/exec/finsc-box-wiki --bench   # Monotonic Box/RecBox microbenchmarks
```

## License

Released under the MIT License.
