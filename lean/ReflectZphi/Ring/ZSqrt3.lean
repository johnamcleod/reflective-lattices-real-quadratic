import ReflectZphi.Ring.Embed

/-!
# The ring `ℤ[√3]` (profile `(a, b) = (3, 0)`)

`ZSqrt3 = QuadraticAlgebra ℤ 3 0`, with `(√3)² = 3`. This is the field of the paper where
(N2) fails. Kernel-checked facts:
- the ring is a domain and a PID, norm-Euclidean via the box bound `3/4`
  (`boxBound_three_zero`; the crude bound of `boxBound_of_small` needs `|a| + |b| ≤ 2`);
- `ε = 2 + √3` is a unit of norm `1`, and **no element has norm `-1`**
  (`norm_ne_neg_one`, norms are `0, 1 mod 3`), so every unit has norm `1`
  (`norm_of_isUnit`): (N2) fails;
- `2ε = (1 + √3)²` and `3 = √3²`: both 2 and 3 ramify, with prime generators
  `1 + √3` and `√3` of norm `-2` and `-3` (`prime_one_add_sqrt3`, `prime_sqrt3`);
- every generator of `(1 + √3)` or `(√3)` has negative norm (`norm_assoc_*`), so these
  ideals have no totally positive generator: the narrow class group is not trivial.
-/

namespace ReflectZphi

open QuadraticAlgebra

abbrev ZSqrt3 := QuadraticAlgebra ℤ 3 0

local notation "Nm" => QuadraticAlgebra.norm

/-- `√3`. -/
def sqrt3 : ZSqrt3 := ⟨0, 1⟩

/-- The fundamental unit `2 + √3` (norm `1`). -/
def eps3 : ZSqrt3 := ⟨2, 1⟩

instance fact_discr_zsqrt3 : Fact (¬ IsSquare (discr (3 : ℤ) 0)) := ⟨by
  rw [discr_def]
  rintro ⟨r, hr⟩
  have h : r * r = 12 := by norm_num at hr; linarith
  have h3 : -4 < r ∧ r < 4 := by constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := h3
  interval_cases r <;> omega⟩

/-- The box bound for `(√3)² = 3`: `-(3/4) N² ≤ e₁² - 3e₂² ≤ N²/4` on the box. -/
theorem boxBound_three_zero : BoxBound 3 0 := by
  intro e1 e2 N hNpos h1 h2
  have a1 : 4 * (e1 * e1) ≤ N * N := by
    have := abs_nonneg e1
    have : (2 * |e1|) * (2 * |e1|) ≤ N * N := by nlinarith
    nlinarith [abs_mul_abs_self e1]
  have a2 : 4 * (e2 * e2) ≤ N * N := by
    have := abs_nonneg e2
    have : (2 * |e2|) * (2 * |e2|) ≤ N * N := by nlinarith
    nlinarith [abs_mul_abs_self e2]
  have hNN : 0 < N * N := mul_pos hNpos hNpos
  rw [abs_lt]
  constructor <;> nlinarith [mul_self_nonneg e1, mul_self_nonneg e2]

theorem zsqrt3_isPID : IsPrincipalIdealRing ZSqrt3 :=
  isPrincipalIdealRing_of_boxBound boxBound_three_zero

theorem sqrt3_mul_self : sqrt3 * sqrt3 = 3 := by decide

theorem norm_eps3 : Nm eps3 = 1 := by decide

theorem isUnit_eps3 : IsUnit eps3 :=
  isUnit_iff_norm_isUnit.mpr (by rw [norm_eps3]; exact isUnit_one)

/-- Norms `x² - 3y²` are `0` or `1` modulo 3. -/
theorem norm_mod_three (z : ZSqrt3) : ((Nm z : ℤ) : ZMod 3) ≠ 2 := by
  rw [norm_def]
  push_cast
  generalize ((z.re : ℤ) : ZMod 3) = x
  generalize ((z.im : ℤ) : ZMod 3) = y
  revert x y
  decide

/-- No element has norm `-1`: (N2) fails. -/
theorem norm_ne_neg_one (z : ZSqrt3) : Nm z ≠ -1 := by
  intro h
  have := norm_mod_three z
  rw [h] at this
  exact this (by decide)

/-- Every unit has norm `1`. -/
theorem norm_of_isUnit {u : ZSqrt3} (hu : IsUnit u) : Nm u = 1 := by
  have h := (isUnit_iff_norm_isUnit.mp hu)
  rcases Int.isUnit_iff.mp h with h1 | h1
  · exact h1
  · exact absurd h1 (norm_ne_neg_one u)

/-- `2ε = (1 + √3)²`: 2 ramifies. -/
theorem two_mul_eps3 : 2 * eps3 = (1 + sqrt3) ^ 2 := by decide

/-- `3 = √3²`: 3 ramifies. -/
theorem three_eq_sqrt3_sq : (3 : ZSqrt3) = sqrt3 ^ 2 := by decide

theorem norm_one_add_sqrt3 : Nm (1 + sqrt3) = -2 := by decide

theorem norm_sqrt3 : Nm sqrt3 = -3 := by decide

private theorem irreducible_of_norm_prime {z : ZSqrt3} {p : ℕ} (pp : p.Prime)
    (hz : (Nm z).natAbs = p) : Irreducible z := by
  constructor
  · rw [isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq, hz]
    exact pp.ne_one
  · intro x y hxy
    have hn := congrArg (fun t => (Nm t).natAbs) hxy
    simp only [map_mul, Int.natAbs_mul, hz] at hn
    rw [isUnit_iff_norm_isUnit, isUnit_iff_norm_isUnit, Int.isUnit_iff_natAbs_eq,
      Int.isUnit_iff_natAbs_eq]
    rcases (Nat.prime_mul_iff.mp (hn ▸ pp)) with ⟨_, h⟩ | ⟨_, h⟩
    · right; exact h
    · left; exact h

/-- `1 + √3` (norm `-2`) is prime: the prime above 2. -/
theorem prime_one_add_sqrt3 : Prime (1 + sqrt3) := by
  have := zsqrt3_isPID
  exact (irreducible_of_norm_prime Nat.prime_two (by rw [norm_one_add_sqrt3]; rfl)).prime

/-- `√3` (norm `-3`) is prime: the prime above 3. -/
theorem prime_sqrt3 : Prime sqrt3 := by
  have := zsqrt3_isPID
  exact (irreducible_of_norm_prime Nat.prime_three (by rw [norm_sqrt3]; rfl)).prime

/-- Every generator of `(1 + √3)` has norm `-2`: since all units have norm `1`, none is
totally positive (a totally positive element has positive norm). -/
theorem norm_assoc_one_add_sqrt3 {u : ZSqrt3} (hu : IsUnit u) : Nm (u * (1 + sqrt3)) = -2 := by
  rw [map_mul, norm_of_isUnit hu, norm_one_add_sqrt3]; rfl

/-- Every generator of `(√3)` has norm `-3`. -/
theorem norm_assoc_sqrt3 {u : ZSqrt3} (hu : IsUnit u) : Nm (u * sqrt3) = -3 := by
  rw [map_mul, norm_of_isUnit hu, norm_sqrt3]; rfl

/-- `ι₁ : √3 ↦ √3` and `ι₂ = σ : √3 ↦ -√3` (as `(0 ± √12)/2`). -/
noncomputable def iota1T : ZSqrt3 →+* ℝ := emb 3 0 1 (by norm_num) (by norm_num)
noncomputable def iota2T : ZSqrt3 →+* ℝ := emb 3 0 (-1) (by norm_num) (by norm_num)

theorem iota1T_sqrt3 : iota1T sqrt3 = Real.sqrt 3 := by
  simp only [iota1T, emb_apply, sqrt3, root]
  have : Real.sqrt 12 = 2 * Real.sqrt 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  norm_num [this]

end ReflectZphi
