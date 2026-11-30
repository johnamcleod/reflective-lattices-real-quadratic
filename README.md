# Rank 3 reflective hyperbolic lattices over real quadratic fields

Code and data for the manuscript *Rank 3 reflective hyperbolic lattices over real quadratic fields*.

The project classifies the strongly squarefree (SSF) reflective hyperbolic lattices of rank 3 over the rings of integers of ℚ(√2), ℚ(√5), ℚ(√13) and ℚ(√3). It uses a field-independent version of Mark's method:

1. The thin part of a chamber (Allcock) gives a short list of root configurations.
2. Each configuration gives finitely many candidate lattices.
3. Each candidate is decided by an exact certificate: a Coxeter polygon if it is reflective, or a loxodromic symmetry if it is not.

The results are:

- **ℤ[√2]:** reproduces Mark's list (144 isometry classes) and finds 2 more classes.
- **ℤ[φ]:** 144 classes. The Lean 4 kernel has checked the reflectivity certificates of all 144 classes and the isometries within each class.
- **ℚ(√13):** 39 classes; 2 candidates are undecided, so there are at most 41.
- **ℤ[√3]** (no unit of norm −1): 89 classes up to similarity L ~ εL, every candidate decided (55 admissible primitive, 34 negative definite at σ, stored as √3·L).
- **Higher dimensions:** for the diagonal classes ⟨−d,1,1⟩, lower bounds for the largest k such that L ⊕ ⟨1⟩ᵏ is reflective.

All computation is in exact arithmetic. Lean is used kernel-only: no `native_decide` and no `sorry`. Imported results enter Lean as explicit hypotheses, not axioms.

## Layout

| Path | Contents |
|---|---|
| [`zphi/`](zphi/) | Python library: exact arithmetic, configurations, candidate lattices, Vinberg's algorithm, certificates |
| [`tools/`](tools/) | Pipeline drivers, cross-checks, certificate emitters, generators for the paper's tables and diagrams |
| [`lean/`](lean/) | Lean 4 + Mathlib development (`ReflectZphi`) and the emitted certificates; the entry point is [`ReflectZphi/Results.lean`](lean/ReflectZphi/Results.lean) |
| [`blueprint/`](blueprint/) | Lean blueprint: the formalised statements of the paper, their Lean names and dependency graph |
| [`data/`](data/) | Results: candidates, classes, certificates, isometries, higher-dimensional chambers |
| [`logs/`](logs/) | The run logs cited as evidence (the rest of the logs are not kept) |
| [`tests/`](tests/) | pytest suite: unit tests, oracle tests against the prototype, validation gates |
| [`prototype/`](prototype/) | The original Python prototype, kept unchanged as a test oracle |
| [`notes/`](notes/) | The step-1 and step-2 notes the computation started from |
| [`methods.md`](methods.md), [`lean-plan.md`](lean-plan.md) | Conventions, pipeline and the design of the Lean development |
| [`report.md`](report.md) | Run report, gate by gate |
| [`DISCREPANCIES.md`](DISCREPANCIES.md), [`OPEN_QUESTIONS.md`](OPEN_QUESTIONS.md) | Every disagreement with the literature, and every unresolved doubt |

## Where the paper refers to the code

Section numbers are those of the current manuscript.

### Part 1: the general method

- **§1 Introduction.** The field enters only as a *profile* (c₀, c₁): [`zphi/fields.py`](zphi/fields.py).
- **§2 Preliminaries.**
  - The implementation checks the hypotheses (H1), (H2) and (N2) before any computation: [`zphi/fields.py#L113`](zphi/fields.py#L113).
  - Exact arithmetic in O: [`zphi/ring.py`](zphi/ring.py) and [`zphi/linalg.py`](zphi/linalg.py).
  - Lean: `zphi_isPID` in [`Ring/ZPhi.lean#L34`](lean/ReflectZphi/Ring/ZPhi.lean#L34).
- **§3 Root norms.**
  - Candidate root norms are the divisors of 2·det (Lemma 3.2), as used in [`zphi/vinberg.py`](zphi/vinberg.py) and [`zphi/vinbergn.py`](zphi/vinbergn.py).
  - Lean: `root_norm_dvd` in [`Cert/RootNorms.lean#L105`](lean/ReflectZphi/Cert/RootNorms.lean#L105).
- **§4 Angles.** The exact Chebyshev test for γ(m), and the choice of the conjugate: [`zphi/boxes.py#L72`](zphi/boxes.py#L72) and [`zphi/fields.py`](zphi/fields.py).
- **§5 Configurations.**
  - Short edges, short pairs and close pairs (Mark's Lemmas 9–11): [`zphi/configs.py`](zphi/configs.py).
  - Boxes and good factorisations (§5.3): [`zphi/boxes.py`](zphi/boxes.py).
  - Parallel close-pair count: [`zphi/count_close.py`](zphi/count_close.py).
- **§6 Candidates.**
  - From a configuration to candidate SSF lattices (hull, SNF, local choices, CRT): [`zphi/lattices.py`](zphi/lattices.py).
  - The local-simplicity filter: [`zphi/lattices.py#L351`](zphi/lattices.py#L351).
  - Driver: [`zphi/run_lattices.py`](zphi/run_lattices.py).
- **§7 Reflectivity.**
  - Rank-3 Vinberg algorithm and the exact polygon certificate: [`zphi/vinberg.py`](zphi/vinberg.py) (`check_polygon`, [L520](zphi/vinberg.py#L520)).
  - Chamber search: [`zphi/chamber.py`](zphi/chamber.py).
  - Boundary walk (§7.4): [`zphi/walk.py`](zphi/walk.py).
  - Non-reflectivity certificates: [`zphi/nonrefl.py`](zphi/nonrefl.py) (`check_nonreflective`, [L71](zphi/nonrefl.py#L71)).
  - Short vectors in definite sublattices: [`zphi/definite.py`](zphi/definite.py).
  - Driver over all candidates: [`tools/run_candidates.py`](tools/run_candidates.py).
  - Re-verification of all certificates: [`tools/verify_all.py`](tools/verify_all.py).

### Part 2: the three fields

- **§8 ℤ[√2].**
  - Mark's appendix, parsed and checked: [`tools/parse_mark_appendix.py`](tools/parse_mark_appendix.py), [`tools/check_mark.py`](tools/check_mark.py) and [`tools/verify_mark.py`](tools/verify_mark.py).
  - Isometry classes of her 522 entries: [`tools/mark_classes.py`](tools/mark_classes.py), giving [`data/mark_classes.json`](data/mark_classes.json).
  - The two new classes: [`data/zsqrt2_rank3.json`](data/zsqrt2_rank3.json).
  - Lean: `zsqrt2_isPID` and `norm_epsSqrt2` in [`Ring/ZSqrt2.lean`](lean/ReflectZphi/Ring/ZSqrt2.lean#L31).
- **§9 ℤ[φ] arithmetic.** Lean, in [`Ring/ZPhi.lean`](lean/ReflectZphi/Ring/ZPhi.lean), [`Ring/Euclid.lean`](lean/ReflectZphi/Ring/Euclid.lean) and [`Ring/Embed.lean`](lean/ReflectZphi/Ring/Embed.lean):

  | Lean name | Location |
  |---|---|
  | `isPrincipalIdealRing` | [`Euclid.lean#L178`](lean/ReflectZphi/Ring/Euclid.lean#L178) |
  | `norm_phi` | [`ZPhi.lean#L39`](lean/ReflectZphi/Ring/ZPhi.lean#L39) |
  | `isUnit_phi` | [`ZPhi.lean#L41`](lean/ReflectZphi/Ring/ZPhi.lean#L41) |
  | `five_eq` | [`ZPhi.lean#L44`](lean/ReflectZphi/Ring/ZPhi.lean#L44) |
  | `norm_piZ` | [`ZPhi.lean#L46`](lean/ReflectZphi/Ring/ZPhi.lean#L46) |
  | `norm_mod_five` | [`ZPhi.lean#L60`](lean/ReflectZphi/Ring/ZPhi.lean#L60) |
  | `prime_two` | [`ZPhi.lean#L104`](lean/ReflectZphi/Ring/ZPhi.lean#L104) |
  | `prime_three` | [`ZPhi.lean#L110`](lean/ReflectZphi/Ring/ZPhi.lean#L110) |
  | `emb_pos_iff` | [`Embed.lean#L90`](lean/ReflectZphi/Ring/Embed.lean#L90) |
- **§12 ℤ[φ] results.**
  - Final export: [`tools/export.py`](tools/export.py), giving [`data/zphi_rank3.json`](data/zphi_rank3.json).
  - Isometry classes and non-isometry: [`tools/cand_classes.py`](tools/cand_classes.py), [`tools/nonisometry.py`](tools/nonisometry.py) and [`zphi/isometry.py`](zphi/isometry.py).
  - The diagonal classes ⟨−d,1,1⟩: [`tools/diagonal_check.py`](tools/diagonal_check.py).
  - Calibration lattices: [`tools/calibration.py`](tools/calibration.py).
  - Arithmetic triangles (Takeuchi's list recomputed): [`zphi/triangles.py`](zphi/triangles.py) and [`tools/triangle_lattices.py`](tools/triangle_lattices.py).
  - Cross-check with AlVin and CoxIter: [`tools/alvin_crosscheck.py`](tools/alvin_crosscheck.py), giving [`data/alvin_crosscheck_5.json`](data/alvin_crosscheck_5.json).
  - Lean: `VinbergChamber` in [`Imported.lean#L82`](lean/ReflectZphi/Imported.lean#L82).
- **§13 ℚ(√13).**
  - Results: [`data/zsqrt13_rank3.json`](data/zsqrt13_rank3.json).
  - AlVin cross-check: [`data/alvin_crosscheck_13.json`](data/alvin_crosscheck_13.json).
  - Lean, in [`Ring/ZSqrt13.lean`](lean/ReflectZphi/Ring/ZSqrt13.lean) unless noted:

    | Lean name | Location |
    |---|---|
    | `boxBound_three_one` | [`Euclid.lean#L88`](lean/ReflectZphi/Ring/Euclid.lean#L88) |
    | `zsqrt13_isPID` | [`#L36`](lean/ReflectZphi/Ring/ZSqrt13.lean#L36) |
    | `norm_eps13` | [`#L41`](lean/ReflectZphi/Ring/ZSqrt13.lean#L41) |
    | `isUnit_eps13` | [`#L43`](lean/ReflectZphi/Ring/ZSqrt13.lean#L43) |
    | `three_eq` | [`#L47`](lean/ReflectZphi/Ring/ZSqrt13.lean#L47) |
    | `thirteen_eq` | [`#L52`](lean/ReflectZphi/Ring/ZSqrt13.lean#L52) |
    | `prime_two_13` | [`#L91`](lean/ReflectZphi/Ring/ZSqrt13.lean#L91) |

- **§14 ℤ[√3]** (without (N2)).
  - Field profile, (N2) test and the normal form √3·L: [`zphi/ring.py`](zphi/ring.py) (`R.flip`, `sq_normalise`) and [`zphi/fields.py`](zphi/fields.py).
  - Results: [`data/zsqrt3_rank3.json`](data/zsqrt3_rank3.json); candidates and classes: [`data/cand_final_3.json`](data/cand_final_3.json) and [`data/cand_classes_3.json`](data/cand_classes_3.json) (747 identifications, 311 of them similarities by ε).
  - Triangles: [`data/triangles_3.json`](data/triangles_3.json) ([`tools/triangle_lattices.py`](tools/triangle_lattices.py) `3`).
  - Diagonal check: [`data/diagonal_3.json`](data/diagonal_3.json) ([`tools/diagonal_check.py`](tools/diagonal_check.py) `200 1 --D=3`).
  - Lean: the ring in [`Ring/ZSqrt3.lean`](lean/ReflectZphi/Ring/ZSqrt3.lean) (`boxBound_three_zero`, `zsqrt3_isPID`, `norm_ne_neg_one`, `norm_of_isUnit`, `two_mul_eps3`, `three_eq_sqrt3_sq`, `prime_one_add_sqrt3`, `prime_sqrt3`, `norm_assoc_one_add_sqrt3`, `norm_assoc_sqrt3`); certificates in [`Data/Cert3/`](lean/ReflectZphi/Data/Cert3/) (generated with `tools/cert_all.py 3 … --sub [--combo]`, checked with `tools/check_split.py 3`; the split window list uses [`Cert/WinFlat.lean`](lean/ReflectZphi/Cert/WinFlat.lean)) and the similarities in [`Data/Iso3_*.lean`](lean/ReflectZphi/Data/).

### Part 3: extensions

- **§15 Higher dimensions.**
  - AlVin and CoxIter runs on L_k: [`tools/d1_diagonal.py`](tools/d1_diagonal.py), giving [`data/d1_diag_5.jsonl`](data/d1_diag_5.jsonl), [`data/d1_diag_13.jsonl`](data/d1_diag_13.jsonl) and [`data/d1_diag_3.jsonl`](data/d1_diag_3.jsonl).
  - The *general implementation* of Vinberg's algorithm in any rank: [`zphi/vinbergn.py`](zphi/vinbergn.py). Cross-check driver: [`tools/d1_crosscheck.py`](tools/d1_crosscheck.py).
  - The *diagonal fast path*: [`zphi/vinbergdiag.py`](zphi/vinbergdiag.py). Driver: [`tools/d1_fast.py`](tools/d1_fast.py), giving [`data/d1_fast_5.jsonl`](data/d1_fast_5.jsonl), [`data/d1_fast_13.jsonl`](data/d1_fast_13.jsonl) and [`data/d1_fast_3.jsonl`](data/d1_fast_3.jsonl).
  - Every AlVin root is a genuine root: [`tools/d1_rootcheck.py`](tools/d1_rootcheck.py).
  - Chamber roots: [`tools/d1_roots.py`](tools/d1_roots.py) and [`tools/d1_roots_ours.py`](tools/d1_roots_ours.py).
  - Root tables (§15.5) and Coxeter diagrams (§15.4): [`tools/d1_tables.py`](tools/d1_tables.py) and [`tools/d1_tikz.py`](tools/d1_tikz.py). The graphs are in [`data/d1_graphs_5/`](data/d1_graphs_5/), [`data/d1_graphs_13/`](data/d1_graphs_13/) and [`data/d1_graphs_3/`](data/d1_graphs_3/).
  - The AlVin crash and its fix (Remark in §15): [`tools/patches/port_alvin.py`](tools/patches/port_alvin.py) and [`logs/redo_m15_9.out`](logs/redo_m15_9.out).
  - McLeod's form (Remark 15.4): [`tools/scratch/mcleod_check.py`](tools/scratch/mcleod_check.py).
  - Novelty (D2; Table 2 and "Which chambers are new" in §15.3): [`tools/d2_novelty.py`](tools/d2_novelty.py) gives [`data/d2_novelty.json`](data/d2_novelty.json), and [`tools/d2_isometry.py`](tools/d2_isometry.py) gives [`data/d2_isometries.json`](data/d2_isometries.json). The sources are in [`notes/d2-novelty.md`](notes/d2-novelty.md).
- **§16 Limitations.** See [`OPEN_QUESTIONS.md`](OPEN_QUESTIONS.md) and [`DISCREPANCIES.md`](DISCREPANCIES.md).

### Appendix

- **Main theorem (Thm 12.1, reflectivity part) in one file.** [`lean/ReflectZphi/Results.lean`](lean/ReflectZphi/Results.lean) (generated by [`tools/emit_results.py`](tools/emit_results.py)) states `all_reflective` for the 144 classes in the paper's numbering. It names, for each class, the isometry certificate linking the matrix printed in A.3 to the certified one, and fails to compile unless every certificate theorem uses only the standard axioms (`#audit_axioms`, [`lean/ReflectZphi/Audit.lean`](lean/ReflectZphi/Audit.lean)).
- **A.1 Imported results.** [`lean/ReflectZphi/Imported.lean`](lean/ReflectZphi/Imported.lean): `AllcockThinPart` ([L35](lean/ReflectZphi/Imported.lean#L35)) and `VinbergChamber` ([L82](lean/ReflectZphi/Imported.lean#L82)). The axiom check is [`lean/scripts/check_axioms.sh`](lean/scripts/check_axioms.sh).
- **A.2 Formal verification of the reflectivity certificates.**
  - Emitters: [`tools/emit_cert.py`](tools/emit_cert.py), [`tools/emit_sub.py`](tools/emit_sub.py), [`tools/emit_lean.py`](tools/emit_lean.py) and [`tools/cert_all.py`](tools/cert_all.py).
  - Kernel checks: [`tools/check_certs.py`](tools/check_certs.py) and [`tools/check_split.py`](tools/check_split.py).
  - Status logs: [`logs/check_5.jsonl`](logs/check_5.jsonl), [`logs/check_split_5.jsonl`](logs/check_split_5.jsonl), [`logs/cert_5.jsonl`](logs/cert_5.jsonl) and [`logs/recheck_5.jsonl`](logs/recheck_5.jsonl).
  - Certificates: [`lean/ReflectZphi/Data/Cert5/`](lean/ReflectZphi/Data/Cert5/). Isometries: [`lean/ReflectZphi/Data/`](lean/ReflectZphi/Data/) (`Iso5_*.lean`).
  - Lean names cited in A.2:

    | Lean name | Location |
    |---|---|
    | `Reflective` | [`Lattice/Basic.lean#L103`](lean/ReflectZphi/Lattice/Basic.lean#L103) |
    | `basisCheck` | [`Cert/Check.lean#L137`](lean/ReflectZphi/Cert/Check.lean#L137) |
    | `polyCheck` | [`Cert/Check.lean#L144`](lean/ReflectZphi/Cert/Check.lean#L144) |
    | `admCheck` | [`Cert/Check.lean#L231`](lean/ReflectZphi/Cert/Check.lean#L231) |
    | `posDef_of_orth` | [`Cert/Check.lean#L237`](lean/ReflectZphi/Cert/Check.lean#L237) |
    | `reflective_of_check` | [`Cert/Check.lean#L365`](lean/ReflectZphi/Cert/Check.lean#L365) |
    | `isChamber_of_cert` | [`Cert/Bridge.lean#L246`](lean/ReflectZphi/Cert/Bridge.lean#L246) |
    | `reflective_of_cert` | [`Cert/Bridge.lean#L292`](lean/ReflectZphi/Cert/Bridge.lean#L292) |
    | `exists_root_in_window` | [`Cert/RootNorms.lean#L395`](lean/ReflectZphi/Cert/RootNorms.lean#L395) |
    | `windowNorms_of_chunks` | [`Cert/WinSplit.lean#L61`](lean/ReflectZphi/Cert/WinSplit.lean#L61) |
    | `segment_lat` | [`Cert/Cells.lean#L112`](lean/ReflectZphi/Cert/Cells.lean#L112) |
    | `cell_oneSign` | [`Cert/Cells.lean#L201`](lean/ReflectZphi/Cert/Cells.lean#L201) |
    | `hone_of_cells` | [`Cert/Cells.lean#L283`](lean/ReflectZphi/Cert/Cells.lean#L283) |
    | `subCheck` | [`Cert/Sublat.lean#L76`](lean/ReflectZphi/Cert/Sublat.lean#L76) |
    | `sub_coords` | [`Cert/Sublat.lean#L105`](lean/ReflectZphi/Cert/Sublat.lean#L105) |
    | `sub_oneSign` | [`Cert/Sublat.lean#L174`](lean/ReflectZphi/Cert/Sublat.lean#L174) |
    | `cellOK_of` | [`Cert/Sublat.lean#L300`](lean/ReflectZphi/Cert/Sublat.lean#L300) |
    | `reflective_of_checkM` | [`Cert/Sublat.lean#L380`](lean/ReflectZphi/Cert/Sublat.lean#L380) |
    | `enumS_of_coverL` | [`Cert/Cover.lean#L136`](lean/ReflectZphi/Cert/Cover.lean#L136) |
    | `checkIso` | [`Cert/Iso.lean#L20`](lean/ReflectZphi/Cert/Iso.lean#L20) |
    | `checkIso_sound` | [`Cert/Iso.lean#L23`](lean/ReflectZphi/Cert/Iso.lean#L23) |
- **A.3–A.6 The lists.** Generated by [`tools/appendix_lists.py`](tools/appendix_lists.py) from [`data/zphi_rank3.json`](data/zphi_rank3.json), [`data/zsqrt2_rank3.json`](data/zsqrt2_rank3.json), [`data/zsqrt13_rank3.json`](data/zsqrt13_rank3.json) and [`data/zsqrt3_rank3.json`](data/zsqrt3_rank3.json).
- **A.7 Code and data.**
  - This repository.
  - AlVin and CoxIter are built from the pinned upstream commits in [`tools/AlVin.commit`](tools/AlVin.commit) and [`tools/CoxIter.commit`](tools/CoxIter.commit), by [`tools/build_alvin.sh`](tools/build_alvin.sh), with the port and fix in [`tools/patches/port_alvin.py`](tools/patches/port_alvin.py).

## Running it

```sh
python3.10 -m venv .venv && .venv/bin/pip install -r requirements.txt   # needs PARI/GP 2.17 (libpari) for cypari2
.venv/bin/pytest                                                       # unit, oracle and gate tests
cd lean && lake exe cache get && lake build                            # the Lean library (Lean v4.35.0, Mathlib v4.35.0)
lean/scripts/check_axioms.sh                                           # axiom audit of the hand-written library
.venv/bin/python tools/check_split.py 5 --olean                        # kernel-check every Z[phi] certificate, then compile
                                                                       #   ReflectZphi/Results.lean (report: logs/results_5.out)
tools/build_alvin.sh                                                   # AlVin + CoxIter, for the cross-checks
```

The long runs were made under [`tools/memcap.sh`](tools/memcap.sh), a memory cap for macOS. The usage of each driver is in its docstring.

The runs were made on macOS (Apple silicon, Homebrew). On Linux the following should work (Debian/Ubuntu package names; this recipe has not been tested):

```sh
sudo apt install pari-gp libpari-dev libgmp-dev zsh cmake libigraph-dev libmpfr-dev   # PARI 2.17 or later is needed;
                                                                                     # build it from source if the distribution's is older
python3.10 -m venv .venv && .venv/bin/pip install -r requirements.txt
.venv/bin/pytest
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh  # Lean via elan; lean/lean-toolchain pins v4.35.0
tools/build_alvin.sh                                                                 # uses the system compiler off macOS
```

`tools/memcap.sh` runs under zsh on Linux too: without macOS's `footprint` it measures the resident set size. Alternatively, cap memory with `systemd-run --user --scope -p MemoryMax=4G <command>`.

Compile `ReflectZphi/Results.lean` with `tools/check_split.py --olean`, not with `lake build`. Lake would recompile every certificate module, with no limit on parallel jobs or memory: more than 25 CPU-hours. The script compiles one module per `lean` process under a memory cap, and reuses the compiled parts whose source is unchanged.

The blueprint is built with [leanblueprint](https://github.com/PatrickMassot/leanblueprint) (plasTeX):

```sh
.venv/bin/pip install leanblueprint                # needs graphviz (pygraphviz)
cd blueprint/src && ../../.venv/bin/plastex -c plastex.cfg web.tex   # writes blueprint/web/
```

## License

Copyright 2026 John Mcleod. Licensed under the [Apache License 2.0](LICENSE). AlVin and CoxIter are not part of this repository; [`tools/build_alvin.sh`](tools/build_alvin.sh) downloads them, and they keep their own licences.
