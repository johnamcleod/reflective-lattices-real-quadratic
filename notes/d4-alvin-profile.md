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

## Experiment 2: the fast-path bounds in `findVector` (AlVin-search)
Patch `tools/patches/alvin_search.py` (on fix + static_cast), build `tools/build_alvin_search.sh`
(`tools/src/AlVin-search`). It narrows the loop ranges only (1: last coordinate from x² = S/q in
both embeddings; 2: k q x_i² ≥ S on a sorted chain to the end, also tested exactly; 3: x_i ≥ 0 as a
loop bound); every exact test of the original body is kept.
- Race on ⟨−(3+5√2),1,1⟩ (`data/d4_alvin_search_race.json`): 4.0 s against 201.8 s (AlVin-fast);
  our fast path takes 25.6 s.
- Acceptance (`tools/d4_alvin_fix.py` with `ALVIN_VARIANT=search`, 600 s,
  `data/d4_alvin_search_{D}.jsonl`), the same 145 reflective diagonal steps:
  - ends on **139** (AlVin-fix: 133); every root genuine, every polytope congruent to our chamber;
  - identical root sets to the pinned AlVin on all steps where it ended, except ⟨−ω,1,1⟩ k = 0, 1
    (the #12 fix, as for AlVin-fix); none of the 133 steps AlVin-fix ends is lost;
  - 6 newly ended: ℤ[ω] −3+9ω (446 s); ℤ[φ] −8+9φ (3.7 s), −8+10φ (99.9 s), −7+8φ (19.1 s),
    −6+8φ (3.9 s), −4+17φ (440 s);
  - still timed out: the 6 ℤ[√3] forms at k = 0 (−9+7√3, −2+3√3, −1+2√3, 3+5√3, 4+3√3, 5+4√3);
  - time on the 133 steps both end: 56 s against 2342 s for AlVin-fix (**42×**);
    ℤ[√2] 13 s vs 674 s, ℤ[φ] 22 s vs 992 s, ℤ[√3] 12 s vs 394 s, ℤ[ω] 9 s vs 282 s.
- So the `bReturn` early stop was not affected on any of the 145 steps. This is an empirical result,
  not a proof: the patch skips values that the original loop would have examined.

## Proof that AlVin-search gives the same output as AlVin-fix
Claim: for every call `findVector(x0, norm)`, AlVin-search appends the same candidates, in the same
order, as AlVin-fix. Hence the run is identical. Two assumptions: the input is a diagonal admissible
form (q_0 < 0 < q_i for i ≥ 1 at the identity embedding id); and the double-precision bounds are
accurate to less than the margin (2 loop steps; true while the coefficients stay far below 2^26).
All comparisons in `findVector` (`isLessThan`, `isGreaterThan`, …) are at id.

Facts about the original loop at level i (prefix x_0..x_{i-1} fixed, S the remaining norm):
- (F1) **State does not depend on history.** After the admissibility block for a value v,
  `qiBilinearProducts[j]` is P_j(v) = (prefix part) + q_i v e_j[i]: the updates by
  (v − qiLastComponent) telescope. At exit the loop subtracts q_i·last, which restores the entry
  state. So the outcome for v (admissible or not, bReturn or not) depends only on the prefix and v,
  not on which earlier values were visited.
- (F2) **Monotone products.** e_j (j ≥ iDimension) are roots that `findVector` found earlier, so
  e_j[i] ≥ 0 at id for i ≥ 1 (the `qi ≥ 0` test). The first iDimension vectors, the stabiliser
  walls, are not in the products. With q_i > 0: if id(v') ≥ id(v), then P_j(v') ≥ P_j(v) at id.
  Later coordinates add q_k x_k e_j[k] ≥ 0. So an inadmissible prefix has no admissible extension,
  and if v is inadmissible, every v' with id(v') ≥ id(v) is inadmissible too.
- (F3) Only values that pass all the exact pre-tests (divisibility, q v² ≤ S at both embeddings,
  v ≥ 0, v ≤ x_prev) enter the admissibility block. Only such values can recurse, add a candidate,
  or set bReturn.

Proof, by induction on the depth (the deepest level first). Let V be the values the patch skips at
one level. Values not in V are visited in the same order with the same outcome (F1), and by
induction their recursive calls give the same candidates. So the outputs can differ only if:
(a) a skipped value would have given a candidate (directly or by recursion) before the original
stopped; or (b) the original stopped (bReturn) at a skipped value v, and the patched run, which
continues, later finds a candidate. The patched run never stops before the original. It stops only
at values that both runs visit, with the same outcome (F1).
- **(3) v < 0 at id.** The exact test `qi ≥ 0` rejects v before the block (F3). Neither (a) nor (b)
  is possible.
- **(2) Sorted chain to the end, k q v² < S, v ≥ 0.** The later coordinates satisfy
  0 ≤ x_m ≤ … ≤ v at id (exact pre-tests), so their norm is at most (k−1) q v² < S − q v². The
  remainder cannot reach 0, so (a) is not possible. For (b): every value that enters the block in the
  patched run passes the exact test k q v'² ≥ S > k q v², so id(v') > id(v) ≥ 0. Since v is
  inadmissible, v' is inadmissible (F2). It gives no candidate and no recursion.
- **(1) Last coordinate, q v² ≠ S.** At the last level, a value adds a candidate only if q v² = S.
  Otherwise nothing happens, except possibly bReturn. So (a) is not possible. For (b): the only
  possible later candidate is the solution v* (q v*² = S, v* ≥ 0 at id; it is unique, because the
  other solution is −v*). The skipped v entered the block, so q v² ≤ S = q v*² at id, which gives
  id(v) ≤ id(v*). Since v is inadmissible, v* is inadmissible too (F2). It is not a candidate in
  either run.

So the candidate lists are equal. This proves the observation of the 145-step acceptance, under the
two assumptions above. The proof does not use the original's comment "the products will grow":
whether that early stop is complete does not matter, because the patched run stops wherever the
original does, or finds nothing more.

Side observation (not tested): that early stop is not obviously complete in either version. The
loop runs by rows (first, then second coefficient), and a later row can hold a smaller id value. For
example, over ℤ[√2], 2 comes after 1+√2. A value that is admissible and smaller than the stop value
can therefore come after the stop. Possible new item for DISCREPANCIES or OPEN_QUESTIONS; not
investigated.

## Next (not done)
- The ℤ[√3] time-outs: profile one of them with AlVin-search.
- An upstream PR for either change (static_cast, search bounds) is outward-facing: user approval
  first. For the search change, the proof above would go in the PR. To remove the floating-point
  assumption, the bounds could be computed with AlVin's exact integer square roots (`iSQRT_quotient`).
