import ReflectZphi.Lattice.Basic
import Mathlib.LinearAlgebra.RootSystem.OfBilinear
import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
import Mathlib.Algebra.Lie.Classical
import ReflectZphi.Geometry.Transfer

/-!
# The basic notions in Mathlib's language (ROADMAP D3, items 1 and 2)

`IsRoot` and `IsReflectionOf` (`Lattice/Basic.lean`) are stated by hand. Here they are
identified with Mathlib's notions for the bilinear map `bilin G = Matrix.toLinearMap₂' G`:

* `isRoot_iff`: `r` is a root iff it is primitive, of totally positive norm, and
  `LinearMap.IsReflective (bilin G) r` (Mathlib's "the norm of `r` is regular and divides
  `2 (r·x)` for all `x`");
* `isReflectionOf_iff`: `g` is the reflection in a root `r` iff it acts as
  `Module.reflection` with the coroot of `r`;
* `isOrthogonal_reflection`: that reflection preserves the form (from
  `LinearMap.IsReflective.isOrthogonal_reflection`);
* `isRoot_reflection`: the reflection in a root maps roots to roots, so `W(L)` permutes the
  roots (from `LinearMap.IsReflective.reflective_reflection`);
* `Jmat_eq_indefiniteDiagonal` (item 6): the Minkowski matrix `Transfer.Jmat` is Mathlib's
  `LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 2) (Fin 1) ℝ`, reindexed along
  `Fin 2 ⊕ Fin 1 ≃ Fin 3`.

The certificate modules do not import this file: the definitions they are checked against
are unchanged, and this file only proves them equivalent to Mathlib's.
-/

namespace ReflectZphi.Lattice

open Matrix QuadraticAlgebra

variable {a b : ℤ}

/-- The bilinear form of `G` as a Mathlib bilinear map. -/
noncomputable def bilin (G : Matrix (Fin 3) (Fin 3) (O a b)) :
    (Fin 3 → O a b) →ₗ[O a b] (Fin 3 → O a b) →ₗ[O a b] O a b :=
  Matrix.toLinearMap₂' (O a b) G

theorem bilin_apply (G : Matrix (Fin 3) (Fin 3) (O a b)) (x y : Fin 3 → O a b) :
    bilin G x y = bil G x y := by
  simp [bilin, bil, Matrix.toLinearMap₂'_apply']

/-- A symmetric Gram matrix gives a symmetric bilinear map. -/
theorem bil_comm {G : Matrix (Fin 3) (Fin 3) (O a b)} (h : Gᵀ = G) (x y : Fin 3 → O a b) :
    bil G x y = bil G y x := by
  unfold bil
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h, dotProduct_comm]

theorem isSymm_bilin {G : Matrix (Fin 3) (Fin 3) (O a b)} (h : Gᵀ = G) :
    LinearMap.IsSymm (bilin G) := by
  refine ⟨fun x y => ?_⟩
  simp only [RingHom.id_apply, bilin_apply]
  exact bil_comm h x y

theorem ne_zero_of_totPos {hd : 0 ≤ (b : ℝ) ^ 2 + 4 * a} {z : O a b} (h : TotPos hd z) :
    z ≠ 0 := by
  rintro rfl
  simp [TotPos] at h

/-- Item 1: `IsRoot` is Mathlib's `IsReflective`, plus primitivity and total positivity. -/
theorem isRoot_iff [IsDomain (O a b)] {hd : 0 ≤ (b : ℝ) ^ 2 + 4 * a}
    {G : Matrix (Fin 3) (Fin 3) (O a b)} {r : Fin 3 → O a b} :
    IsRoot hd G r ↔
      Primitive r ∧ TotPos hd (bil G r r) ∧ (bilin G).IsReflective r := by
  constructor
  · intro h
    refine ⟨h.primitive, h.totPos, ?_, ?_⟩
    · rw [bilin_apply]
      exact IsRegular.of_ne_zero (ne_zero_of_totPos h.totPos)
    · intro y
      simpa [bilin_apply] using h.dvd y
  · rintro ⟨hp, ht, hR⟩
    exact ⟨hp, ht, fun x => by simpa [bilin_apply] using hR.dvd_two_mul x⟩

/-- Item 1: the reflection in a root is Mathlib's `Module.reflection` with the coroot. -/
theorem isReflectionOf_iff {G : Matrix (Fin 3) (Fin 3) (O a b)} {r : Fin 3 → O a b}
    (hR : (bilin G).IsReflective r) (g : Matrix (Fin 3) (Fin 3) (O a b)) :
    IsReflectionOf G r g ↔
      ∀ x, g *ᵥ x = Module.reflection (LinearMap.IsReflective.coroot_apply_self (bilin G) hR) x := by
  have key : ∀ x : Fin 3 → O a b, bil G r r • Module.reflection
      (LinearMap.IsReflective.coroot_apply_self (bilin G) hR) x =
      bil G r r • x - (2 * bil G r x) • r := by
    intro x
    rw [Module.reflection_apply, smul_sub, smul_smul,
      ← bilin_apply, ← bilin_apply, LinearMap.IsReflective.apply_self_mul_coroot_apply]
  constructor
  · intro h x
    funext i
    apply hR.regular.left
    have := congrFun ((h x).trans (key x).symm) i
    simpa [Pi.smul_apply, smul_eq_mul, bilin_apply] using this
  · intro h x
    rw [h x, key x]

/-- Item 2: the reflection in a root preserves the form. -/
theorem isOrthogonal_reflection {G : Matrix (Fin 3) (Fin 3) (O a b)} (hG : Gᵀ = G)
    {r : Fin 3 → O a b} (hR : (bilin G).IsReflective r) :
    (bilin G).IsOrthogonal
      (Module.reflection (LinearMap.IsReflective.coroot_apply_self (bilin G) hR)) :=
  LinearMap.IsReflective.isOrthogonal_reflection (bilin G) hR (isSymm_bilin hG)

/-- Item 2: the reflection in a root maps roots to roots (`W(L)` permutes the roots). -/
theorem isRoot_reflection [IsDomain (O a b)] {hd : 0 ≤ (b : ℝ) ^ 2 + 4 * a}
    {G : Matrix (Fin 3) (Fin 3) (O a b)} (hG : Gᵀ = G) {r s : Fin 3 → O a b}
    (hr : IsRoot hd G r) (hs : IsRoot hd G s) :
    IsRoot hd G (Module.reflection (LinearMap.IsReflective.coroot_apply_self (bilin G)
      (isRoot_iff.mp hr).2.2) s) := by
  set hR := (isRoot_iff.mp hr).2.2
  set ρ := Module.reflection (LinearMap.IsReflective.coroot_apply_self (bilin G) hR)
  have horth := isOrthogonal_reflection hG hR
  have hnorm : bil G (ρ s) (ρ s) = bil G s s := by
    rw [← bilin_apply, ← bilin_apply]; exact horth s s
  obtain ⟨hp, ht, hS⟩ := isRoot_iff.mp hs
  refine isRoot_iff.mpr ⟨?_, hnorm ▸ ht,
    LinearMap.IsReflective.reflective_reflection (bilin G) (isSymm_bilin hG) hR hS⟩
  -- primitivity: `ρ` is an involutive linear map, so a common divisor of the coordinates
  -- of `ρ s` divides those of `s = ρ (ρ s)`
  intro c hc
  apply hp c
  choose t ht using hc
  have hst : ρ s = c • t := funext fun i => by simp [ht i]
  have : s = c • ρ t := by
    rw [← map_smul, ← hst]
    exact (Module.involutive_reflection _ s).symm
  intro i
  exact ⟨ρ t i, by rw [congrFun this i]; simp⟩

/-- Item 6: `Jmat = diag(1, 1, -1)` is Mathlib's indefinite diagonal matrix of signature
`(2, 1)`, reindexed along `finSumFinEquiv : Fin 2 ⊕ Fin 1 ≃ Fin 3`. -/
theorem Jmat_eq_indefiniteDiagonal :
    ReflectZphi.Transfer.Jmat = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin 2) (Fin 1) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ReflectZphi.Transfer.Jmat, LieAlgebra.Orthogonal.indefiniteDiagonal] <;> rfl

end ReflectZphi.Lattice
