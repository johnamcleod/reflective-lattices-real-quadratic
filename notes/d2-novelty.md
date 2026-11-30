# D2: novelty check against the literature (started 2026-11-30)

Working notes. The ROADMAP D2 asks for a known/new column per reflective form (rank 3 and the D1 series) and a summary in the paper. "Known" has two levels here:

- **lattice known:** the same lattice (up to isometry, or similarity where classes are taken up to similarity) is stated reflective in a source;
- **polytope known:** the chamber appears, as a Coxeter polytope, in a classification or list, without the lattice.

## Sources

| Source | Where | Status | Relevant content |
|---|---|---|---|
| Bugaenko 1984 (Moscow Univ. Math. Bull. 39) | not available; via McLeod 2013 §3.2, Guglielmetti 2017 §6.8.3, Felikson's page | secondary | ⟨−φ,1ⁿ⟩ reflective for n ≤ 7 |
| Bugaenko 1990, 1992 | not available | secondary only (Bogachev's page: unimodular over ℚ(√5) reflective for n ≤ 7; Bottinelli 2021 §7.6.1: −2φ ⊕ E₇, E₈) | nothing found in our families |
| Guglielmetti thesis 2017 | `papers/guglielmetti_thesis_2017.{pdf,txt}` | read §6.8, App. A.1, A.3 | see below |
| Mcleod thesis 2013 | `papers/mcleod_thesis_2013.txt` | read §3.2 | ℤ[φ]: d = 3+2√5 (#10), −3+2√5 (#9), norms 1, 2 only (DISCREPANCIES #8) |
| Bogachev 2020, arXiv:2003.11944 | `papers/bogachev_2003.11944.{pdf,txt}` | read §6 | Thm 6.2: unimodular over ℚ(√13) reflective iff n ≤ 4 (4, 9, 40 facets) |
| Bottinelli thesis 2021 (Neuchâtel) | `papers/bottinelli_thesis_2021.{pdf,txt}` | read §7.6 | ℚ(√5) only E₆–E₈ in dims 6–8; AlVin misses a root over ℚ(cos 2π/7) |
| Mark 2018 / thesis 2015 | arXiv:1512.01133; thesis PDF 403 | rank 3 over ℤ[√2] only | not our fields (the thesis title is about ℤ[√2]; contents not checked) |
| Allcock 2012, Nikulin 2000 | — | over ℤ | not our fields |
| Takeuchi 1977 (via Nagano–Shiga) | — | used in §12/§14/§15 | arithmetic triangles |
| Tumarkin 2007 (EJC 14 R69, arXiv:math/0406226): compact n+3, complete for n ≥ 4 | `papers/felikson/f3.pdf` (Felikson's reproduction of the tables) | diagrams compared by eye | see below |
| Kaplinskaya 1974; Felikson's "straight prisms" | Guglielmetti App. A.1; `papers/felikson/prisms.pdf` | compared | dimension 3 prisms: infinite families + gluings of two straight prisms |
| Esselmann (n+2, dim 4) | `papers/felikson/ess.pdf` | — | none of ours is a product of two simplices (our dim-4 6-facet chamber is ⟨−√5⟩, k = 2, a known lattice) |
| Felikson–Tumarkin n+4; Ma–Zheng | not fetched | — | our n+4 chambers: dim 3 (not classified), dim 5 ⟨−√5⟩ k = 3 and dim 7 ⟨−φ⟩ k = 5 (known lattices) |
| Bogachev's survey page; Belolipetsky 2016 | — | — | no rank-3 classification over ℚ(√5), ℚ(√13), ℚ(√3) is listed ("Other ground fields: open problem") |

## Rank 3

No classification over ℤ[φ], ℤ[ω] or ℤ[√3] was found. So all three lists are new as classifications. Individual lattices already identified in the paper:
- §12: #2 (Bugaenko), #1, #6 (Guglielmetti), #9, #10 (Mcleod), and Takeuchi's triangles.
- Over ℤ[ω]: ⟨−ε,1,1⟩ (Bogachev Thm 6.2, n = 2; ε = 1+ω ≡ −2+ω) and ⟨−(3+3ω),1,1⟩ (Guglielmetti).
- Over ℤ[√3]: ⟨−(3+2√3),1,1⟩ ≅ #1 and ⟨−√3,1,1⟩ = #5 (Guglielmetti, n = 2 rows of his table).

To do: identify all of these by explicit isometry where not yet done (ℤ[ω], ℤ[√3]).

## D1 series: lattice level

| Field | Form | Source statement | Ours |
|---|---|---|---|
| ℚ(√5) | ⟨−φ,1ⁿ⟩ (#2) | reflective iff n ≤ 7 (Bugaenko 1984) | k_A = 5 ✓ |
| ℚ(√5) | ⟨−(1+3Θ₅),1ⁿ⟩ = ⟨−√5φ²⟩ (#1) | n ≤ 5; A.3: n = 6 non-reflective (Guglielmetti) | k_A = 3 ✓ |
| ℚ(√5) | ⟨−(1+2Θ₅)⟩ = ⟨−φ³⟩ ≅ #2 | n ≤ 7 [Bug84] | ✓ |
| ℚ(√13) | ⟨−(3+√13)/2,1ⁿ⟩ = ⟨−ε⟩ ≅ ⟨−(−2+ω)⟩ | iff n ≤ 4, with 4, 9, 40 facets (Bogachev 2020, Thm 6.2) | k_A = 2, with 4, 9, 40 walls ✓ |
| ℚ(√13) | ⟨−3−3Θ₁₃⟩ = ⟨−(3+3ω)⟩ | n ≤ 2 (Guglielmetti) | k_A = 0 ✓ |
| ℚ(√13) | ⟨−Θ₁₃,1,1,1⟩ = ⟨−ω,1,1,1⟩ | **non-reflective** (Guglielmetti A.3) | **reflective** (L₁, 10-wall chamber): DISCREPANCIES #10 |
| ℚ(√3) | ⟨−(3+2Θ₃),1ⁿ⟩ ≅ ⟨−(−3+2√3)⟩ (#1) | n ≤ 4, "new" in dim 4; A.3: n = 5 non-reflective | k_A = 2 ✓ |
| ℚ(√3) | ⟨−Θ₃,1ⁿ⟩ = ⟨−√3⟩ (#5) | n ≤ 3, "new" in dim 3; A.3: n = 4 non-reflective | k_A = 1 ✓ |

Not in any source found: the series of the other ℤ[φ] classes with k_A ≥ 1 (#5, #9 beyond n = 3, #10, #11, #34, #35, #45, #46, #52); ℤ[ω] d = ω (k_A = 1); ℤ[√3] #3 (±1+√3, k_A = 1); and the whole ⟨ε⟩^k series.

## D1 series: polytope level

Dimension = 2 + k, facets = walls. Matched by eye against the drawings (caveat: visual reading of the PDFs, convention double = 4, triple = 5, dashed = ultraparallel; checked on Bugaenko's dim-8 diagram):
- **dim 4, 7 facets (n+3; Tumarkin's list is complete for n ≥ 4):**
  - #5 (d = −2+2φ), k = 2: Table 4, p. 4, row 1, column 3 (pendant 5-edge, 6-cycle with labels 3, 3, 4 and three dashed edges, no diagonals);
  - #11 (d = −3+3φ), k = 2: Table 4, p. 4, row 3, column 1 (heptagon type; an explicit vertex bijection matches all 10 edges).
  - So both polytopes are known; the lattices realising them are not stated in the sources.
- **dim 3, 5 facets (triangular prisms):**
  - #1 (√5): Kaplinskaya Γ³₄,₁₀ (straight; arithmetic per Guglielmetti A.1);
  - #5: Γ⁵₄ (straight; arithmetic);
  - #11: a gluing of two different straight prisms (side triangle π/4, π/4, π/5);
  - ℤ[√3] #1: the double of a straight prism with side triangle (2, 3, 12).
  - Dimension-3 prisms are infinite families, so "known" here means only "in the classified families".
- **No classification covers the others:** dim 3 with ≥ 6 facets; dim 4 with 9, 10, 12, 40 facets; dim 5 with 13; dim 6 with 18. Felikson's page lists no compact polytopes in dims 4–6 beyond these classifications.

## Decisions and results (2026-11-30)

- User: "Both 1 and 2 - only keep the diagrams for new examples". Status per chamber: `data/d2_novelty.json` (`tools/d2_novelty.py`).
- Tumarkin matches now checked by program (graph isomorphism against a hand transcription of the two drawings, in `tools/d2_novelty.py`); the transcription is the manual step.
- Triangular prisms: no matching needed. A compact Coxeter polytope is simple, so a compact 3-polytope with 5 facets is a triangular prism, and these are all in Kaplinskaya's classification.
- `tools/d2_isometry.py`: all unit-square identities d_source = u² d hold. ⟨−(∓1+√3),1,1⟩⊕⟨ε⟩ ≅ ⟨−(±1+√3),1,1,1⟩ (explicit isometries, λ = 1). ⟨−(−3+2√3),1,1⟩⊕⟨ε⟩ has a chamber congruent to that of ⟨−√3,1,1,1⟩, but no similarity exists (exhaustive search over wall bijections and units).
- Paper: Table tab:d1-novelty, "Which chambers are new", Remark rem:omega, the extended literature table, Guglielmetti §6.8.3.3 cited in rem:mcleod, and the known rank-3 members named in §14 and §15.

## ℤ[√2] (added 2026-11-30, for the higher-dimensional paper)

- D1 for ℤ[√2] was run at the user's request (refactor into three papers, the third covering all fields). Diagonal stage: 88 forms, 26 reflective, all in the 146-class list; all 27 π/4 classes diagonal (`data/diagonal_2.json`). Series: `data/d1_diag_2.jsonl`; checks `d1_rootcheck_2`, `d1_fast_2` (all 41 reflective steps confirmed), `d1_crosscheck_2` (running).
- Literature: Bugaenko 1990 ⟨−(1+√2),1ⁿ⟩ iff n ≤ 6 (via Guglielmetti §6.8.3.2); Guglielmetti ⟨−(5+4√2),1ⁿ⟩ n ≤ 5; Bogachev arXiv:2003.11944v5, Theorem C (signature (3,1)) and Prop. 7.3 ⟨−(7+6√2),1,1,1⟩.
- **DISCREPANCIES #11:** in Theorem C, no.6 ≅ no.1 and no.4 ≅ no.2 (unit squares); the published facet counts/diagrams for no.4 and no.6 are AlVin polytopes that are not chambers (`tools/d2_bogachev_check.py`).
- Guglielmetti's non-diagonal ⟨−√2, 3+√2, 1, 1⟩ (§6.8.3.1) has the same determinant −(2+3√2) as our open L₁ for d = 2+3√2, but is **not isometric, nor similar**: at π = 3+√2 (norm 7) the rank-1 π-modular Jordan components are ⟨π⟩ and ⟨−√2π⟩, ratio −√2 ≡ 3, a non-square in 𝔽₇; signature-preserving similarities scale by ε^{2j}. Our implementation confirms it reflective (20 walls, genuine roots); ⟨−(2+3√2),1,1,1⟩ stayed undetermined after 6766 s (`data/d2_gugl_sqrt2.json`). So that step stays open.
- Status (`data/d2_novelty.json`): 15 reflective L_k (k ≥ 1): 10 known lattices, 1 known polytope, 4 new. L₂ for √2 (compact 4-polytope, 8 facets) is Burcroff's type G13, third drawing (arXiv:2201.03437v2, App. A, p. 67; `papers/burcroff/`): missing faces computed exactly, drawing transcribed and matched by program, dotted weights determined by the rank condition (`tools/d2_burcroff_check.py`, `data/d2_burcroff_check.json`). Not compared with Ma–Zheng's list. Her code (GitHub agburcroff/Cox_d-Polytopes_with_dplus4_Facets) needs a Wolfram kernel and publishes no output list.

## Open items

1. ~~Definition of "known"~~ (decided, above).
2. ~~Discrepancy #10: paper remark~~ (Remark rem:omega). It is still not checked against Guglielmetti's 16 vectors (his list is not in the thesis text we have).
3. ~~Explicit isometries for ℤ[ω], ℤ[√3]~~ (unit squares, `data/d2_isometries.json`).
6. ~~Compare L₂ for ⟨−√2⟩ (8 facets, dimension 4) with the Ma–Zheng/Burcroff list~~ (Burcroff G13, 2026-11-30).
4. Sources not obtained: Bugaenko 1990/1992, Mark's 2015 dissertation (HTTP 403), Kaplinskaya 1974 original, Felikson–Tumarkin n+4 papers (needed only for dimension-3 or known-lattice cases).
5. ~~A machine check of the Tumarkin matches~~ (done, except the transcription).
