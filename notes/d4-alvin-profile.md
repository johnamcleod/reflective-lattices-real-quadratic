# AlVin performance profile (ROADMAP D4 step 4, 2026-12-01)

Question (user): can our diagonal "fast path" (`zphi/vinbergdiag.py`) be added to AlVin?

Test form: ⟨−(3+5√2),1,1⟩ over ℚ(√2) (`-k="Q[sqrt 2]" -qf "-3-5T,1,1"`), reflective, 12 walls.
Fast path: 25.6 s (`data/d1_fast_2.jsonl`). Corrected AlVin (`tools/src/AlVin-fix`): 553 s
(`data/d4_alvin_fix_2.jsonl`), 677 s in the race below (machine shared with leanchecker).

## Profile (macOS `sample`, 30 s at t = 15, 200, 430 s; `logs/d4_alvin_profile_sqrt2_3+5_t*.txt`)
- ~100% of samples in `QuadraticInteger_AlVin::findVector` (recursive search over x1..xn);
  generating the x0 candidates (`computeNextAlVinFractions`) is negligible on this form.
- 69–72% of all samples in `dynamic_cast` (and `type_info::operator==`, `is_equal`, the dyld
  stub), called from `QuadraticInteger::multiplyBy`, `isDivisibleBy`, `set` on
  `const AlgebraicInteger *` arguments.

## Experiment 1: static_cast (done)
`tools/patches/alvin_static_cast.py`: the 21 `dynamic_cast` in `quadraticinteger.cpp` become
`static_cast` (no result is null-tested; every argument there is a `QuadraticInteger`).
Built by `tools/build_alvin_fast.sh` into `tools/src/AlVin-fast` (on top of the x0 fix).
Race (`data/d4_alvin_fast_race.json`, same conditions, consecutive): AlVin-fast 144.0 s,
AlVin-fix 676.9 s, **4.7×**, identical output (12 roots, same order).

## Why the fast path is faster still (reading `findVector`, not yet measured)
AlVin already searches only non-negative, sorted coordinates for equal diagonal coefficients
(`iComponentLessThan`), as the fast path does. The remaining differences:
1. AlVin enumerates the last coordinate in a box loop and accepts when the remaining norm is 0;
   the fast path takes an exact square root of the remaining norm (one loop level less).
2. AlVin has no lower bound x_i² ≥ N_rem/k (k coordinates left, each ≤ x_i).
3. AlVin's loops start at negative values (`iFirstMin = -iFirstMax - 1`, `iSecMin = -iTemp - 1`)
   and reject x < 0 only after the multiplications, divisibility test and norm comparisons.
The source has "TODO: incorporer la valeur MAX pour les composantes" at that point.

## Next (not done)
- Experiment 2: 1–3 in AlVin's `findVector` (diagonal case with equal coefficients), then the
  same race and the 145-step acceptance of `tools/d4_alvin_fix.py`.
- An upstream PR for either change is outward-facing: user approval first.
