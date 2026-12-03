# Roadmap: scope beyond TASK.md

TASK.md defines the original project (rank 3, ℤ[φ], with ℤ[√2] as validation). This
file records the scope extensions requested by the user since then, in order of priority.

## Active

### R1. More fields (requested 2026-11-13; complete list added 2026-11-14)
The method is field-generic under (H1), (H2) and (N2) (paper, Part I).

**Decision (2026-11-19): scope restricted to d ∈ {2, 5, 13}.** These are the fields that are Euclidean by rounding (d ∈ {2, 3, 5, 13}) and have a unit of norm −1 (excludes d = 3); they all satisfy the same assumptions. The other fields below need different assumptions (a non-rounding Euclidean quotient for d = 17, 29, 37, 41, 73; no (N2) for the rest) and are excluded from the manuscript for now. The table is kept for reference.

**Complete scope (reference).** There are exactly 16 norm-Euclidean real quadratic fields (Chatland–Davenport 1950; Barnes–Swinnerton-Dyer 1952; survey: Lemmermeyer 1995): ℚ(√d) for d ∈ {2, 3, 5, 6, 7, 11, 13, 17, 19, 21, 29, 33, 37, 41, 57, 73}. Of these, exactly 8 also have a unit of norm −1, so satisfy (N2):

| d | ω | (c0, c1) | fundamental unit (norm −1) | status |
|---|---|---|---|---|
| 2 | √2 | (2, 0) | 1 + √2 | done (validation; 146 classes) |
| 5 | (1+√5)/2 | (1, 1) | φ | done (144 classes) |
| 13 | (1+√13)/2 | (3, 1) | 1 + ω = (3+√13)/2 | done: exactly 39 classes (the last 2 candidates certified non-reflective 2026-12-01, Q10) |
| 17 | (1+√17)/2 | (4, 1) | 4 + √17 = 3 + 2ω | excluded for now (needs the prerequisite below) |
| 29 | (1+√29)/2 | (7, 1) | (5+√29)/2 = 2 + ω | excluded for now (needs the prerequisite below) |
| 37 | (1+√37)/2 | (9, 1) | 6 + √37 = 5 + 2ω | excluded for now (needs the prerequisite below) |
| 41 | (1+√41)/2 | (10, 1) | 32 + 5√41 = 27 + 10ω | excluded for now (needs the prerequisite below) |
| 73 | (1+√73)/2 | (18, 1) | 1068 + 125√73 = 943 + 250ω | excluded for now (needs the prerequisite below) |

**Prerequisite for d = 17, 29, 37, 41, 73.**
- Division with remainder by rounding coordinates bounds |N(remainder)| by d/16 · |N(divisor)| for ω = (1+√d)/2, and by d/4 for ω = √d. This is below 1 only for d ∈ {2, 3, 5, 13}.
- **Python:** `zphi/ring.py` `ediv` must search the nearby quotients, keeping one with |N(r)| < |N(b)|. The existing guard already raises if rounding fails.
- **Lean:** (H1) needs a new proof for these rings, since `BoxBound` fails. Published proofs (d = 73 especially) are delicate. Fallback: prove only that O is a PID, if the formal development needs nothing stronger.

**Decision (2026-11-23): d = 3 (ℤ[√3]) is next.** ℚ(√3) satisfies (H1) (Euclidean by rounding) and (H2) but not (N2): ε = 2+√3 has norm +1, so the narrow class number is 2. No classification over ℤ[√3] is known (literature review, 2026-11-23); the 10 arithmetic triangles over ℚ(√3) (Takeuchi; re-derived by hand: (2,3,12), (2,4,12), (2,6,12), (2,12,12), (3,3,6), (6,6,6), (4,4,6), (3,4,12), (3,12,12), (6,12,12)) are the acceptance test. User decisions:
- Include **both σ-sign families**: primitive lattices positive definite at σ (then (det L) lies in the non-trivial narrow class) and those negative definite at σ (similar only to non-primitive positive ones, e.g. √3·L). Planned as a second pipeline run with the σ-sign flipped.
- The user has asked Alice Mark about the (U1) case of her thesis (OPEN_QUESTIONS Q11).
Order: (1) Part I without (N2) (paper; the three done fields must come out unchanged); (2) ring refactor (ideal key mod all units vs sign class mod unit squares; `tp_normalise`, `fields.validate`), regression on d = 2, 5, 13; (3) √3 short edge / short pair counts; (4) full run, both σ-signs, isometry classes up to L ~ εL; (5) Takeuchi check, AlVin on diagonal ⟨−α, 1, 1⟩.

**Later (outside the method as stated).**
- The 8 norm-Euclidean fields without a unit of norm −1, d ∈ {3, 6, 7, 11, 19, 21, 33, 57}: (N2) must first be removed from Part I.
- Relaxing (H1) to class number 1 would bring in more fields. Finiteness is then not guaranteed (it is open whether there are infinitely many real quadratic fields of class number 1).
- Fields of degree > 2 would need (H2) dropped.

**Paper:** the introduction ("The fields in scope") states the list of 16, the 8 in scope, and the prerequisite.

### R2. Lean certificate checkers (Part B)
See `lean-plan.md` §§3, 6 and 7. This runs side by side with R1, at low priority.

**R2a. Translation certificates in Lean (referee report 2, M1(b); author: later, 2026-12-01).**
Formalise Proposition 7.5 (translation certificate) and check the 1290 non-reflectivity
certificates over ℤ[φ] (and the 446 over ℤ[ω]) in the kernel. The pieces needed:
- the mirror enumeration of Lemma 7.4 ("exactly m mirrors through v", "no mirror meets (x, v)"),
  using the Fincke–Pohst machinery already in the development (ball covers of the segment);
- sign checks and the exact trace test tr g > 3;
- the integrality, unit-determinant and isometry checks for g (as for the class isometries).
Until then the certificates are re-checked by the independent PARI/GP checker (`tools/indep/`).

## Deferred (start only when R1, R2 and the rest of TASK.md are complete)

### D1. Higher-dimensional extensions (requested 2026-11-13; started 2026-11-18 at the user's request, alongside the Lean checks)
- **Stage 1 (running):** diagonal classes by AlVin, `tools/d1_diagonal.py` -> `data/d1_diag_{D}.jsonl`.
  A k where AlVin does not end within the time limit is recorded as "open", never as non-reflective.
Each reflective rank-3 lattice L found here is the root of a series

    L_k = L ⊕ ⟨1⟩^k   (append x_{3}², …, x_{2+k}²),   k = 0, 1, 2, …,

of hyperbolic lattices of rank 3 + k (ℍ^{2+k}).
- **Goal:** for every reflective class, and for every field, determine the largest k for which L_k is reflective.
  - Reflective L_k must be certified by a chamber.
  - The first non-reflective L_k must be certified by a non-reflectivity witness.
- **Justification for stopping at the first failure:** a result of Bugaenko, cited by Mark, shows that non-reflectivity propagates upwards in k: if L_k is not reflective, then neither is L_{k+1}.
  - **Located:** Bugaenko 1990, Theorem 2, restated as Mcleod's thesis Theorem 3.0.8 (`papers/mcleod_thesis_2013.txt`). If f = f′ ⊕ ⟨unimodular⟩, the polytope of f′ is a face of that of f; hence L_k non-reflective ⇒ L_{k+1} non-reflective. This holds for any hyperbolic f′, not only diagonal ones. To be checked against Bugaenko's original.
  - **Known anchors over ℤ[φ]** (Mcleod §3.2; his f_dⁿ has n squares, so n = 2 + k):
    - ⟨−φ,1,…⟩: reflective for n ≤ 7 (Bugaenko 1984), so k_max = 5;
    - ⟨−(3+2√5),1,…⟩: reflective at n = 2, not at n = 3 (loxodromic isometry), so k_max = 0;
    - ⟨−(−3+2√5),1,…⟩: reflective at n = 3 (a cube), higher n open, so k_max ≥ 1.
  - These are regression anchors for D1, and prior results for D2.
  - The exact statement, its hypotheses (for example whether it needs ⟨1⟩ summands specifically, or uses the face orthogonal to a root), and the precise reference must be confirmed from the source before use. See OPEN_QUESTIONS Q9.
  - Candidate sources:
    - Bugaenko, Moscow Univ. Math. Bull. 39 (1984);
    - Bugaenko, Selecta Math. Soviet. 9 (1990) 263–271;
    - Bugaenko, *Arithmetic crystallographic groups generated by reflections, and reflective hyperbolic lattices* (1992).
  - Mark's arXiv paper cites all three, but in the text we have only for the modification of Vinberg's algorithm.
- **Order (user, 2026-11-13):** start with the diagonal forms ⟨−d,1,…,1⟩, which AlVin handles, to reduce the computational burden. Non-diagonal classes come after.
- **ℤ[√3] (user, 2026-11-27):** extend D1 to the 89 classes over ℤ[√3], after the current ℤ[√3] goal (rank 3, Lean, manuscript) is finished.
  - Family positive definite at σ: L_k = L ⊕ ⟨1⟩^k, as for the other fields.
  - Family negative definite at σ (stored as √3·L): L ⊕ ⟨1⟩ would be indefinite at σ, so not admissible; use √3·L ⊕ ⟨1⟩^k instead.
  - Classes are up to similarity L ~ εL; check that k_max is a similarity invariant (ε·(L ⊕ ⟨1⟩^k) = εL ⊕ ⟨ε⟩^k, and ⟨ε⟩ ≇ ⟨1⟩ since ε is not a square).
  - Order as for the other fields: diagonal classes first by AlVin (from `data/diagonal_3.json`), then the non-diagonal ones once a rank ≥ 4 Vinberg exists. Output `data/d1_diag_3.jsonl`, `data/d1_graphs_3.jsonl`.
  - **Status (2026-11-29): diagonal forms done.** All 22 reflective ⟨−d,1,1⟩ (19 classes) were run with AlVin, the fast path and the general implementation.
    - k_A = 2 for 1 form (d = −3+2√3; AlVin's own help example ⟨−(3+2√3),1⁴⟩ is its L₂), 1 for 3, and 0 for 12.
    - 6 forms are open for AlVin at k = 0, but the fast path finds them reflective there.
    - Every reflective chamber was found by two programs. The one gap is the general implementation on d = −3+2√3 at k = 2, stopped after 2.4 h.
    - The 22 first open steps are undetermined.
    - Paper: §13, a ℤ[√3] block in tab:kmax, 5 diagrams for k ≥ 1.
    - **⟨ε⟩^k series (user, 2026-11-29: "Run the series first"): done.**
      - `tools/d1_diagonal.py 3 --eps` gives `data/d1_diag_3_eps.jsonl`.
      - k_A^ε = 1 for −3+2√3, √3 and ±1+√3; 0 for the other 18.
      - All 4 reflective steps were confirmed by the general implementation, up to congruence (`tools/d1_eps_check.py`).
      - At k = 1 the ⟨1⟩ and ⟨ε⟩ chambers are never congruent, so the two series differ. Pair #3 cross-checks: ε-series(d) ≅ 1-series(εd).
      - Not run: the mixed sums ⟨1⟩^a ⊕ ⟨ε⟩^b.
    - Not done: the σ-negative family and the non-diagonal classes. These need rank-≥4 Vinberg on non-diagonal Gram matrices; the general implementation exists but has not been run on them.
- **Tools:**
  - AlVin covers diagonal L, which includes the 38 classes ⟨−d,1,1⟩ over ℤ[φ] and their analogues over the other fields.
  - Non-diagonal L ⊕ ⟨1⟩^k: the general rank-n implementation (`zphi/vinbergn.py`, arbitrary Gram matrix) exists. Non-reflectivity certificates in rank ≥ 4 do not.
  - **Non-diagonal classes over ℤ[φ] (started 2026-12-01):** `tools/d1_nondiag.py` runs the 106 non-diagonal classes, k = 1, 2, … while reflective, 600 s per step, v0 the G-orthogonal complement of a positive coordinate plane; output `data/d1_nondiag_5.jsonl`. After the first night (stopped 2026-12-01 07:55; restartable): 15 of 106 classes, 23 steps; k_A = 2 for 3 classes, 1 for 2, 0 for 10; all reflective chambers compact, no errors; ~30 min per class. Not yet cross-checked by a second program (AlVin cannot take non-diagonal forms).
  - Vinberg's bound (no reflective arithmetic forms in dimension ≥ 30) caps k.
- **Paper:** a new Part or section, "Higher-dimensional extensions", with a table of k_max per class (stub added 2026-11-13).
  - **Diagrams (user, 2026-11-18):** "all the reflective groups for n>3 should have diagrams in the manuscript". Read as: every reflective L_k of rank n = 3 + k > 3 (k ≥ 1) gets its Coxeter diagram in the manuscript. The diagrams are drawn from the Coxeter graphs that AlVin writes (CoxIter format), which `tools/d1_diagonal.py` keeps in `data/d1_graphs_{D}/`.

### D2. Novelty check against the literature (requested 2026-11-13)
For every reflective form found (rank 3, and the higher-dimensional ones from D1), determine whether it is new.
- **Sources to compare against:**
  - Bugaenko (1984, 1990, 1992);
  - Guglielmetti's thesis and the AlVin data;
  - Mcleod's thesis;
  - Mark (2018) for ℤ[√2];
  - Nikulin;
  - Belolipetsky's survey and the references in these.
  - the complete classifications of compact hyperbolic Coxeter n-polytopes with n+3 and n+4 facets (user note, 2026-11-24; check the exact references and their scope before citing: Tumarkin for n+3, Felikson–Tumarkin and later work for n+4). These are combinatorial, up to isometry of the polytope. In dimension 2 (rank 3) polygons with k ≥ 4 sides come in (k−3)-parameter families, so an angle-sequence match does not identify the group: a match needs the Gram matrix of the polytope (lengths as well as angles), compared up to similarity. They matter most for the higher-dimensional series (D1), where the polytopes are rigid.
- **Method:** compare up to isometry. Use invariants first (determinant ideal, chamber shape), then explicit isometries, as in gate A.3.4.
- **Output:** a per-form column "known (reference) / new". A form counts as new only if it is absent from every source checked; record which sources were checked.
- **Paper:** add the column to the tables, and a summary of what is new.
- **Order (user, 2026-11-29):** (1) slow verification of the ℤ[√3] candidates, (2) D1 for ℤ[√3], (3) D2. D2 waits for D1 over ℤ[√3], so that known higher-dimensional polytopes over ℤ[√3] are identified as well.
- **Status (2026-11-30): started.** The source survey and the higher-dimensional comparison are in `notes/d2-novelty.md`. Found: DISCREPANCIES #10 (Guglielmetti: ⟨−ω,1,1,1⟩ non-reflective; ours reflective). 
- **Definition of "known" (user, 2026-11-30):** "Both 1 and 2 - only keep the diagrams for new examples": known = the lattice is stated reflective in a source, *or* its chamber is a polytope of a published classification (or congruent to the chamber of a known lattice); a lattice isometric to another one in the table is a duplicate. Only the new ones get a Coxeter diagram.
- **Status (2026-11-30): D1 series done.** Of the 35 reflective L_k (k ≥ 1): 14 known lattices, 5 known polytopes (2 Kaplinskaya prisms, 2 Tumarkin n+3, 1 congruent to the chamber of ⟨−√3,1,1,1⟩ but not similar), 2 duplicates (ε-series of class #3, explicit isometries), 14 new. Paper: Table tab:d1-novelty, paragraph "Which chambers are new", Remark rem:omega (DISCREPANCIES #10), 14 diagrams. Data: `data/d2_novelty.json` ([`tools/d2_novelty.py`](tools/d2_novelty.py)), `data/d2_isometries.json` ([`tools/d2_isometry.py`](tools/d2_isometry.py)). Rank 3: the lists are new as classifications; the known members are named in §§12, 14, 15. Remaining: sources not obtained (notes/d2-novelty.md, open items).
- **ℤ[√2] added (2026-11-30, user: run D1 for √2 for the higher-dimensional paper).** Diagonal stage, series, root check and fast path done; general implementation running. Novelty: 10 known lattices, 1 known polytope (Burcroff G13, 2026-11-30), 4 new. DISCREPANCIES #11 (Bogachev Theorem C duplicates). Generators now take `--fields=` and `--out=`; the defaults reproduce the original manuscript's files byte for byte.
- **Order and scope (user, 2026-11-24):** start after the ℤ[√3] work is finished. Once the known/new column exists, remove the already-known diagrams from the manuscript (keep the new ones, cite the known ones).

### D3. Lean improvements (requested 2026-11-24)
The user's list, kept as given (numbering kept for reference). Notes in *italics* are mine.

**Use library material**
1. Replace `IsRoot`'s divisibility condition with Mathlib's `LinearMap.IsReflective`, and the reflection with `Module.reflection`.
2. Derive "reflections lie in O(L)" and "W(L) permutes the roots" from `isOrthogonal_reflection` and `reflective_reflection`.
3. Restate `Admissible` using Mathlib's quadratic-form signature, keeping the det test as an equivalent lemma.
4. Use `NumberField.InfinitePlace` for the two real embeddings, with a bridge to `ι₁` and `ι₂`.
5. Transport the main theorems to `𝓞 ℚ(√5)` (and the √2, √13 and √3 cases) via QuadraticIntegers, or via Mathlib if that work has been upstreamed.
6. Use `LieAlgebra.Orthogonal.indefiniteDiagonal` in place of `Jmat`.
7. Replace `import Mathlib` with targeted imports, and make the data files import only the checker and bridge modules.

**Contribute to Mathlib**
8. A generic norm-Euclidean `EuclideanDomain` instance for `QuadraticAlgebra` from a box bound (`Euclid.lean`).
9. Real embeddings of real quadratic orders, with the exact sign test (`Embed.lean`).
10. Totally positive elements of a totally real field, with basic API.
11. Reverse Cauchy–Schwarz and future-cone convexity for Lorentzian forms (`Minkowski.lean`).
12. The hyperboloid model: sheets, distance, hyperplanes and half-spaces (`Hyperbolic.lean`, `Chamber.lean`).
13. Compactness of polygons cut out by half-planes (`Polygon.lean`).

**Shrink the verified boundary (follow-up projects)**
14. Prove completeness of the enlargement step using `Submodule.smithNormalForm`: every lattice between Λ and H appears in the list.
15. Formalise the configuration enumeration of §5 (Lemmas 5.2–5.4, formula (1) for ν) and prove that the generated candidate list is complete.
16. Formalise the hull and local-simplicity tests (§6).
17. Formalise the non-reflectivity certificates in full, including Lemma 7.6's mirror-count and empty-segment hypotheses, for all candidates (1290 ℤ[φ] + 1093 ℤ[√2] + 444 ℤ[ω], plus 748 ℤ[√3]).
18. Extend the reflectivity certificates in Lean from ℤ[φ] to ℤ[√2] and ℤ[ω] (and ℤ[√3]).
19. Prove Allcock's thin-part theorem in Lean, removing the `AllcockThinPart` hypothesis.
20. Prove Vinberg's chamber theorem in rank 3, removing the `VinbergChamber` hypothesis.
21. Prove Poincaré's polygon theorem for compact Coxeter polygons, giving reflectivity from conditions (1)–(2) alone.
22. Prove that the polygon reflection group is a Coxeter group, giving a `CoxeterSystem` term for W(L).
23. Prove Gauss–Bonnet for hyperbolic polygons, to certify the index statements (e.g. the index-2 McLeod comparison).
24. Prove Bugaenko's face theorem (Corollary 14.2), for the higher-rank monotonicity claims.
25. Formalise the isometry classification: invariant ι is an isometry invariant, and the isometry certificates (*for ℤ[√3]: up to similarity by ε*).
26. Formalise the unit and narrow-class bookkeeping needed for (N2)-failing fields (√3, 6, 7, 11, …).

**Reproducibility and trust**
27. Run `lean4checker` on the final build and report the result in the paper.
28. Report `#print axioms` for each main theorem in the paper.
29. Pin the exact Mathlib commit and archive the Lean build artefacts with a DOI. *Conflicts with the standing no-Zenodo/no-DOI decision (code and data cited by repo URL + commit): ask before acting; meanwhile pin the commit only.*
30. Add CI that rebuilds the Lean development on each change to the certificate generators.

**Status (2026-11-30).**
- Done: **1, 2, 6** as proved equivalences in `lean/ReflectZphi/Lattice/MathlibBridge.lean`: `isRoot_iff` (IsRoot = primitive + totally positive + `LinearMap.IsReflective`), `isReflectionOf_iff` (= `Module.reflection` with the coroot), `isOrthogonal_reflection`, `isRoot_reflection` (W(L) permutes the roots), `Jmat_eq_indefiniteDiagonal`. The definitions themselves are kept, so the certificates need no recheck; axioms within propext, Classical.choice, Quot.sound.
- **3** (done): `lean/ReflectZphi/Lattice/Signature.lean`: `sig21_iff` (det < 0 and a positive vector iff Mathlib's `sigPos = 2`, `sigNeg = 1`, via the spectral theorem) and `admissible_iff_sig`.
- **7**: the data files already import only checker, bridge and ring modules. `import Mathlib` remains in 6 hand-written modules (Euclid, Mat3, Enum, WinFlat, Hyperbolic, Minkowski); replacing it changes every certificate's dependencies and needs the full recheck (~12 h), so it is to be done together with the next such recheck.
- **27**: `tools/run_leanchecker.py` replays every module with the toolchain's `leanchecker` (adaptive batches; ~6 GB per process for the Mathlib environment, so in practice 2 modules per process, ~50 s each, ~19 h in all). The root module and the three aggregators (`Results`, `Data.Cert3`, `Data.Cert5`) are excluded: their environment (>9 GB) does not fit next to other jobs, and their own declarations only combine theorems that are replayed in their own modules. Results in `logs/leanchecker.jsonl` (finished 2026-12-03): of 2718 modules, 2536 replayed, none rejected. Not replayed on this 16 GB machine: the 4 excluded modules and 179 class modules (81 of the 89 over ℤ[√3], 98 of the 144 over ℤ[φ]) whose environment exceeds the memory (9–14.5 GB with a 9 GB cap; a solo pass with a 14.5 GB cap was killed at 15.5 GB on the first one). All 2413 submodules of these class modules are replayed. The class modules still contain their own `decide +kernel` cover checks, so these are checked only by `lake build`. Closing the gap needs a machine with ≥32 GB, or moving the cover theorems into submodules.
- **28**: done in the papers (Paper 1 App., Paper 2 §6: `#print axioms` and `#audit_axioms` results).
- **30**: `.github/workflows/lean.yml` written (core build + axioms; certificates in 24 shards); not yet run on GitHub (needs a push).
- Not started: **4, 5** (InfinitePlace bridge; transport to `𝓞 ℚ(√5)` etc.), **8–13** (Mathlib contributions: outward-facing, need the user's approval), **14–26** (formalisation projects: completeness of enumeration, Allcock, Vinberg, Poincaré, Gauss–Bonnet, …; each a project of its own), **29** (DOI: ask first).

### D4. Can the gap between AlVin and our implementation be fixed in AlVin? (requested 2026-11-30)
User: "investigate whether the gap between Alvin and our implementation can be fixed in Alvin". Investigation first; whether to patch, and whether to send anything upstream, is decided afterwards.
- **The gap, as documented so far** (AlVin pinned at `tools/AlVin.commit` = d92006a8, plus the memory fix in `tools/patches/port_alvin.py`, DISCREPANCIES #9):
  - **Wrong polytope (correctness).** AlVin can end with a polytope bounded by only some of the mirrors: the polytope of a finite-index reflection subgroup, not the chamber. Its roots are genuine, so its *reflectivity* conclusion holds, but its facet count and Coxeter diagram are wrong.
    - #7, ⟨−ω,1,1⟩ over ℤ[(1+√13)/2], rank 3: a pentagon (index 3) instead of our quadrilateral. AlVin misses the root (ω−1, ω, 0), of norm 6−2ω.
    - #10, ⟨−ω,1,1,1⟩: 15 walls against our 10.
    - #11, over ℤ[√2], non-reduced coefficients: ⟨−(11+8√2),1,1,1⟩ gives 17 walls against 6; ⟨−(7+5√2),1,1,1⟩ gives 5 walls, not congruent to the chamber. With the unit-square-reduced coefficients 1+2√2 and 1+√2, AlVin's output agrees with ours.
    - Not seen over ℤ[φ]: AlVin's rank-3 roots equal our chambers for all 32 forms it finishes.
    - Published results inherit the wrong polytopes. Bogachev's Theorem C facet counts and diagrams for no. 4 and no. 6 do. So, probably, does Guglielmetti's involution certificate for ⟨−ω,1,1,1⟩ (#10).
  - **Time-outs (performance).** In 14 cases AlVin does not finish at k = 0 within 600 s, but the diagonal fast path does (`data/d1_fast_{D}.jsonl`, role "known" with no AlVin k_A):
    - ℤ[φ], 6 forms: d = −12+14φ, −8+9φ, −8+10φ, −7+8φ, −6+8φ, −4+17φ;
    - ℤ[ω], 1 form: −3+9ω;
    - ℤ[√3], 6 forms: −9+7√3, −2+3√3, −1+2√3, 3+5√3, 4+3√3, 5+4√3;
    - ℤ[√2], 1 form: 3+5√2.
- **Steps:**
  1. Minimal reproducers: the forms above, with our chamber as the expected output (`data/d1_fast_*`, `logs/vn13.jsonl`, `data/d2_bogachev_check.json`).
  2. Locate the cause of the missed roots. Test first whether AlVin's list of candidate root norms (`find*PossibleNorms*`) contains 6−2ω up to unit squares for ⟨−ω,1,1⟩, and the missing norms for 11+8√2. Test second whether the vectors of a given norm are all enumerated (bounds, ordering by distance to v₀). Why ℤ[φ] is unaffected is part of the question.
  3. If a fix is found, add it as a patch in `tools/patches/port_alvin.py`, as for #9. Then rerun the D1 root and chamber checks (`tools/d1_rootcheck.py`, `tools/d1_crosscheck.py`, `tools/alvin_crosscheck.py`) on all four fields. Acceptance: on every reproducer, the patched AlVin returns our chamber, up to units or congruence. Everywhere it already agreed, the output is identical.
  4. Time-outs: profile the 14 cases against the fast path (`zphi/vinbergdiag.py`) to see what AlVin spends the time on (norm list, enumeration, or the CoxIter checks along the way).
  5. Upstream (rgugliel/AlVin): an issue or pull request is outward-facing, so ask the user first.
- **Status (2026-12-01): steps 1–5 done; issue and PR open upstream.**
  - Step 2: AlVin's norm list contains 6−2ω (hypothesis 1 refuted). The cause is a rounding error in the lower bound of the first coordinate (`computeNextAlVinFractions`): C++ truncating division makes the "ceil" one too large for odd negative values (DISCREPANCIES #12).
  - Step 3: fix `tools/patches/fix_alvin_x0.py`, built separately by `tools/build_alvin_fix.sh` (`tools/src/AlVin-fix`; the pinned build is unchanged). Acceptance (`tools/d4_alvin_fix.py`, `data/d4_alvin_fix_{D}.jsonl`): on all 145 reflective diagonal steps of the four fields, the fixed AlVin ends on 133, every polytope congruent to our chamber with genuine roots; identical to the pinned output on all 131 steps where the pinned version ended, except ⟨−ω,1,1⟩ and ⟨−ω,1,1,1⟩ (now 4 and 10 walls). #7, #10, #11 explained; Bogachev's Table 4 roots are the pinned AlVin's.
  - Step 4: 12 of the 14 time-outs remain (2 now end: 3+5√2 and −12+14φ). A profile of −9+7√3 (`logs/d4_alvin_profile_sqrt3_-9+7.txt`): after 90 s only the 2 stabiliser walls are found; the time is spent generating first-coordinate candidates (`computeNextAlVinFractions`) and in `dynamic_cast` inside the virtual number comparisons. A cost of the enumeration order, not a correctness problem; no fix attempted.
  - Step 4, follow-up (user request 2026-12-01, `notes/d4-alvin-profile.md`): about 70% of AlVin's time is `dynamic_cast` in `findVector`; a `static_cast` build (AlVin-fast) is 4.7× faster with identical output. With the fast-path search bounds added (AlVin-search, `tools/patches/alvin_search.py`), the 145-step acceptance ends on 139 steps (all genuine, congruent, identical to AlVin-fix where both end), 42× faster than AlVin-fix; only the 6 ℤ[√3] k = 0 forms still time out. Not sent upstream (needs approval).
  - Step 5 (user approval 2026-12-01): issue https://github.com/rgugliel/AlVin/issues/15 and PR https://github.com/rgugliel/AlVin/pull/16 (branch `fix-xmin-ceil` of the fork johnamcleod/AlVin, commit ff9eb63 on d92006a; text in ASD-STE100). Awaiting the maintainer.
- **Effect on the papers:** none on any stated result. Reflectivity rests on genuine roots plus our own chambers, and every chamber is cross-checked by our implementations. With a fix, though, AlVin could serve as an independent check of the chambers over ℤ[ω] and of the non-reduced coefficients, and the "[AlVin]" diagrams over ℤ[ω] could be confirmed (Paper 3, `sec:zsqrt13`).
