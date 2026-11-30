import ReflectZphi.Lattice.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
import Mathlib.Analysis.Matrix.Spectrum

/-!
# `Admissible` in terms of Mathlib's signature (ROADMAP D3, item 3)

`Admissible` (`Lattice/Basic.lean`) states signature `(2,1)` at `ι₁` by a determinant test:
`det < 0` and some vector of positive norm. Here this test is shown equivalent to Mathlib's
signature of the quadratic form, `QuadraticForm.sigPos = 2` and `QuadraticForm.sigNeg = 1`
(`sig21_iff`), and `Admissible` is restated with it (`admissible_iff_sig`).

The proof diagonalises a real symmetric matrix by the spectral theorem: its form is isometric
to the weighted sum of squares of its eigenvalues (`isometryEigen`), whose signature
Mathlib computes (`sigPos_weightedSumSquares`), and its determinant is the product of the
eigenvalues. The certificate modules do not import this file.
-/

namespace ReflectZphi.Lattice

open Matrix QuadraticForm QuadraticMap

section Real

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma toQuadraticForm'_apply_real (B : Matrix n n ℝ) (x : n → ℝ) :
    B.toQuadraticForm' x = x ⬝ᵥ (B *ᵥ x) := by
  simp [Matrix.toQuadraticForm', Matrix.toLinearMap₂'_apply']

/-- The orthogonal matrix of eigenvectors, as a real matrix. -/
noncomputable abbrev eigU {B : Matrix n n ℝ} (hB : B.IsHermitian) : Matrix n n ℝ :=
  (hB.eigenvectorUnitary : Matrix n n ℝ)

lemma star_eigU_mul {B : Matrix n n ℝ} (hB : B.IsHermitian) : star (eigU hB) * eigU hB = 1 :=
  Unitary.coe_star_mul_self _

lemma eigU_mul_star {B : Matrix n n ℝ} (hB : B.IsHermitian) : eigU hB * star (eigU hB) = 1 :=
  Unitary.coe_mul_star_self _

lemma spectral_real {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B = eigU hB * diagonal hB.eigenvalues * star (eigU hB) := by
  conv_lhs => rw [hB.spectral_theorem]
  simp [eigU]

/-- The form of a real symmetric matrix is isometric to the weighted sum of squares of its
eigenvalues, by `x ↦ Uᵀ x`. -/
noncomputable def isometryEigen {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    QuadraticMap.IsometryEquiv B.toQuadraticForm' (weightedSumSquares ℝ hB.eigenvalues) where
  toLinearEquiv := LinearEquiv.ofLinearMap (Matrix.toLin' (star (eigU hB))) (Matrix.toLin' (eigU hB))
    (by rw [← Matrix.toLin'_mul, star_eigU_mul hB, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, eigU_mul_star hB, Matrix.toLin'_one])
  map_app' x := by
    change weightedSumSquares ℝ hB.eigenvalues (star (eigU hB) *ᵥ x) = _
    rw [toQuadraticForm'_apply_real, weightedSumSquares_apply]
    conv_rhs => rw [spectral_real hB]
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
      Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      ← mulVec_transpose]
    simp [dotProduct, mulVec_diagonal, smul_eq_mul, mul_left_comm]

lemma sigPos_eq_card {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    sigPos B.toQuadraticForm' = {i | 0 < hB.eigenvalues i}.ncard :=
  sigPos_of_equiv_weightedSumSquares ⟨isometryEigen hB⟩

lemma sigNeg_eq_card {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    sigNeg B.toQuadraticForm' = {i | hB.eigenvalues i < 0}.ncard :=
  sigNeg_of_equiv_weightedSumSquares ⟨isometryEigen hB⟩

lemma det_eq_prod {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    B.det = ∏ i, hB.eigenvalues i := by
  simpa using hB.det_eq_prod_eigenvalues

lemma exists_pos_iff {B : Matrix n n ℝ} (hB : B.IsHermitian) :
    (∃ v : n → ℝ, 0 < v ⬝ᵥ (B *ᵥ v)) ↔ ∃ i, 0 < hB.eigenvalues i := by
  constructor
  · rintro ⟨v, hv⟩
    by_contra h
    push Not at h
    have := (isometryEigen hB).map_app v
    rw [toQuadraticForm'_apply_real, weightedSumSquares_apply] at this
    have hle : ∑ i, hB.eigenvalues i • ((isometryEigen hB) v i * (isometryEigen hB) v i) ≤ 0 :=
      Finset.sum_nonpos fun i _ => by
        rw [smul_eq_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (h i) (mul_self_nonneg _)
    linarith
  · rintro ⟨i, hi⟩
    refine ⟨(isometryEigen hB).symm (Pi.single i 1), ?_⟩
    have := (isometryEigen hB).symm.map_app (Pi.single i 1)
    rw [toQuadraticForm'_apply_real] at this
    rw [this, weightedSumSquares_apply]
    simpa [Pi.single_apply] using hi

end Real

/-- Three real weights: negative product and some positive weight iff exactly two are
positive and one negative. -/
lemma sig21_weights (w : Fin 3 → ℝ) :
    (w 0 * w 1 * w 2 < 0 ∧ ∃ i, 0 < w i) ↔
      ({i | 0 < w i}.ncard = 2 ∧ {i | w i < 0}.ncard = 1) := by
  simp only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter,
    Fin.sum_univ_three, Fin.exists_fin_succ]
  rcases lt_trichotomy (w 0) 0 with h0 | h0 | h0 <;>
  rcases lt_trichotomy (w 1) 0 with h1 | h1 | h1 <;>
  rcases lt_trichotomy (w 2) 0 with h2 | h2 | h2 <;>
  simp [h0, h1, h2, h0.le, h1.le, h2.le, not_lt.mpr, mul_neg_of_pos_of_neg,
    mul_neg_of_neg_of_pos, mul_pos_of_neg_of_neg] <;>
  first
  | nlinarith [mul_pos_of_neg_of_neg h0 h2]
  | nlinarith [mul_pos_of_neg_of_neg h1 h2]

/-- Item 3: for a real symmetric `3×3` matrix, the determinant test of `Admissible` is
signature `(2,1)` in Mathlib's sense. -/
theorem sig21_iff {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.IsHermitian) :
    (B.det < 0 ∧ ∃ v : Fin 3 → ℝ, 0 < v ⬝ᵥ (B *ᵥ v)) ↔
      (sigPos B.toQuadraticForm' = 2 ∧ sigNeg B.toQuadraticForm' = 1) := by
  rw [det_eq_prod hB, exists_pos_iff hB, sigPos_eq_card hB, sigNeg_eq_card hB,
    Fin.prod_univ_three]
  exact sig21_weights _

/-- Item 3: `Admissible` restated with Mathlib's signature at `ι₁`. -/
theorem admissible_iff_sig {a b : ℤ} (hd : 0 ≤ (b : ℝ) ^ 2 + 4 * a)
    (G : Matrix (Fin 3) (Fin 3) (O a b)) :
    Admissible hd G ↔
      Gᵀ = G ∧ sigPos (G.map (ι₁ hd)).toQuadraticForm' = 2 ∧
        sigNeg (G.map (ι₁ hd)).toQuadraticForm' = 1 ∧ (G.map (ι₂ hd)).PosDef := by
  have herm : Gᵀ = G → (G.map (ι₁ hd)).IsHermitian := fun h => by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ← transpose_map, h]
  constructor
  · intro h
    obtain ⟨hp, hn⟩ := (sig21_iff (herm h.symm)).mp ⟨h.det_neg, h.exists_pos⟩
    exact ⟨h.symm, hp, hn, h.posDef₂⟩
  · rintro ⟨hs, hp, hn, hd₂⟩
    obtain ⟨hdet, hpos⟩ := (sig21_iff (herm hs)).mpr ⟨hp, hn⟩
    exact ⟨hs, hdet, hpos, hd₂⟩

end ReflectZphi.Lattice
