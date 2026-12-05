/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# The classical Gaussian-quadrature weights

The three classical weights of Gaussian quadrature and the facts a weighted polynomial
integral needs from them: every polynomial moment is integrable over the support, the weight is
nonnegative on the support, and it is strictly positive and continuous on the interior.

* `laguerreWeight α x = x ^ α * exp (-x)` on `[0, ∞)`, for `-1 < α`;
* `hermiteWeight x = exp (-x ^ 2)` on `ℝ`;
* `jacobiWeight α β x = (1 - x) ^ α * (1 + x) ^ β` on `[-1, 1]`, for `-1 < α` and `-1 < β`.

The powers `x ^ α`, `(1 - x) ^ α` and `(1 + x) ^ β` are real powers (`Real.rpow`), so the
Laguerre and Jacobi weights may be unbounded at the ends of the support. The Laguerre moments
reduce to the convergence of the Euler integral for `Γ`, the Hermite moments to the Gaussian
moment bounds, and the Jacobi moments to the integrability of `x ^ r` near `0` for `-1 < r`,
after splitting `[-1, 1]` at `0`. The Legendre weight `1` is `jacobiWeight 0 0`
(`jacobiWeight_zero_zero`).

The interiors of the supports are `interior_Ici : interior (Ici a) = Ioi a` and
`interior_Icc : interior (Icc a b) = Ioo a b` from Mathlib.

## References

* NIST Digital Library of Mathematical Functions, §18.3 Definitions, Version 1.2.8 (2026-09-15),
  <https://dlmf.nist.gov/18.3>. Table 18.3.1 for the three weights, their intervals and the
  conditions `α, β > -1`.
* NIST Digital Library of Mathematical Functions, §5.2 Definitions, Version 1.2.8 (2026-09-15),
  <https://dlmf.nist.gov/5.2>. (5.2.1), Euler's integral for `Γ`, for the Laguerre moments.
-/

@[expose] public section

open MeasureTheory Set

namespace CAS.Continuum

noncomputable section

variable {α β : ℝ}

/-! ### Laguerre -/

/-- The generalized Laguerre weight `x ^ α * exp (-x)` on `[0, ∞)`. -/
def laguerreWeight (α : ℝ) (x : ℝ) : ℝ := x ^ α * Real.exp (-x)

/-- For `-1 < α`, every moment `x ^ k * laguerreWeight α x` is integrable on `[0, ∞)`. -/
theorem laguerreWeight_integrableOn_moment (hα : -1 < α) (k : ℕ) :
    IntegrableOn (fun x ↦ x ^ k * laguerreWeight α x) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  have hs : 0 < α + k + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine (Real.GammaIntegral_convergent hs).congr_fun (fun x hx ↦ ?_) measurableSet_Ioi
  dsimp only [laguerreWeight]
  rw [show α + k + 1 - 1 = (k : ℝ) + α by ring, Real.rpow_add hx, Real.rpow_natCast]
  ring

/-- The Laguerre weight is nonnegative on `[0, ∞)`. -/
theorem laguerreWeight_nonneg (x : ℝ) (hx : x ∈ Ici 0) : 0 ≤ laguerreWeight α x :=
  mul_nonneg (Real.rpow_nonneg hx α) (Real.exp_pos _).le

/-- The Laguerre weight is strictly positive on the interior `(0, ∞)` of `[0, ∞)`. -/
theorem laguerreWeight_pos (x : ℝ) (hx : x ∈ interior (Ici (0 : ℝ))) :
    0 < laguerreWeight α x := by
  rw [interior_Ici] at hx
  exact mul_pos (Real.rpow_pos_of_pos hx α) (Real.exp_pos _)

/-- The Laguerre weight is continuous on the interior `(0, ∞)` of `[0, ∞)`. -/
theorem laguerreWeight_continuousOn : ContinuousOn (laguerreWeight α) (interior (Ici 0)) := by
  rw [interior_Ici]
  exact (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ne_of_gt hx)).mul
    (Real.continuous_exp.comp continuous_neg).continuousOn

/-! ### Hermite -/

/-- The Hermite weight `exp (-x ^ 2)` on `ℝ`. -/
def hermiteWeight (x : ℝ) : ℝ := Real.exp (-x ^ 2)

/-- Every moment `x ^ k * hermiteWeight x` is integrable on `ℝ`. -/
theorem hermiteWeight_integrableOn_moment (k : ℕ) :
    IntegrableOn (fun x ↦ x ^ k * hermiteWeight x) univ := by
  have h := integrable_rpow_mul_exp_neg_mul_sq one_pos (s := k)
    (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  simp only [Real.rpow_natCast, neg_mul, one_mul] at h
  exact h.integrableOn

/-- The Hermite weight is nonnegative everywhere. -/
theorem hermiteWeight_nonneg (x : ℝ) : 0 ≤ hermiteWeight x :=
  (Real.exp_pos _).le

/-- The Hermite weight is strictly positive everywhere. -/
theorem hermiteWeight_pos (x : ℝ) : 0 < hermiteWeight x :=
  Real.exp_pos _

/-- The Hermite weight is continuous. -/
theorem hermiteWeight_continuous : Continuous hermiteWeight :=
  Real.continuous_exp.comp (continuous_pow 2).neg

/-! ### Jacobi -/

/-- The Jacobi weight `(1 - x) ^ α * (1 + x) ^ β` on `[-1, 1]`. -/
def jacobiWeight (α β : ℝ) (x : ℝ) : ℝ := (1 - x) ^ α * (1 + x) ^ β

/-- For `-1 < α` and `-1 < β`, every moment `x ^ k * jacobiWeight α β x` is integrable on
`[-1, 1]`. -/
theorem jacobiWeight_integrableOn_moment (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    IntegrableOn (fun x ↦ x ^ k * jacobiWeight α β x) (Icc (-1) 1) := by
  rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one, integrableOn_union]
  constructor
  · -- On `[-1, 0]` the factor `(1 + x) ^ β` is integrable and `x ^ k * (1 - x) ^ α` is
    -- continuous.
    have h : IntegrableOn (fun x : ℝ ↦ (1 + x) ^ β) (Icc (-1) 0) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      simpa using (intervalIntegral.intervalIntegrable_rpow' hβ (a := 0) (b := 1)).comp_add_left 1
    have hc : ContinuousOn (fun x : ℝ ↦ x ^ k * (1 - x) ^ α) (Icc (-1) 0) :=
      (continuousOn_pow k).mul ((continuousOn_const.sub continuousOn_id).rpow_const
        fun x hx ↦ Or.inl (show (1 : ℝ) - x ≠ 0 by linarith [hx.2]))
    refine (h.mul_continuousOn hc isCompact_Icc).congr_fun (fun x _ ↦ ?_) measurableSet_Icc
    simp only [jacobiWeight]
    ring
  · -- On `[0, 1]` the factor `(1 - x) ^ α` is integrable and `x ^ k * (1 + x) ^ β` is
    -- continuous.
    have h : IntegrableOn (fun x : ℝ ↦ (1 - x) ^ α) (Icc 0 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one]
      simpa using (intervalIntegral.intervalIntegrable_rpow' hα (a := 1) (b := 0)).comp_sub_left 1
    have hc : ContinuousOn (fun x : ℝ ↦ x ^ k * (1 + x) ^ β) (Icc 0 1) :=
      (continuousOn_pow k).mul ((continuousOn_const.add continuousOn_id).rpow_const
        fun x hx ↦ Or.inl (show (1 : ℝ) + x ≠ 0 by linarith [hx.1]))
    refine (h.mul_continuousOn hc isCompact_Icc).congr_fun (fun x _ ↦ ?_) measurableSet_Icc
    simp only [jacobiWeight]
    ring

/-- The Jacobi weight is nonnegative on `[-1, 1]`. -/
theorem jacobiWeight_nonneg (x : ℝ) (hx : x ∈ Icc (-1) 1) : 0 ≤ jacobiWeight α β x :=
  mul_nonneg (Real.rpow_nonneg (by linarith [hx.2]) α) (Real.rpow_nonneg (by linarith [hx.1]) β)

/-- The Jacobi weight is strictly positive on the interior `(-1, 1)` of `[-1, 1]`. -/
theorem jacobiWeight_pos (x : ℝ) (hx : x ∈ interior (Icc (-1 : ℝ) 1)) :
    0 < jacobiWeight α β x := by
  rw [interior_Icc] at hx
  exact mul_pos (Real.rpow_pos_of_pos (by linarith [hx.2]) α)
    (Real.rpow_pos_of_pos (by linarith [hx.1]) β)

/-- The Jacobi weight is continuous on the interior `(-1, 1)` of `[-1, 1]`. -/
theorem jacobiWeight_continuousOn :
    ContinuousOn (jacobiWeight α β) (interior (Icc (-1) 1)) := by
  rw [interior_Icc]
  exact ((continuousOn_const.sub continuousOn_id).rpow_const
    fun x hx ↦ Or.inl (show (1 : ℝ) - x ≠ 0 by linarith [hx.2])).mul
    ((continuousOn_const.add continuousOn_id).rpow_const
      fun x hx ↦ Or.inl (show (1 : ℝ) + x ≠ 0 by linarith [hx.1]))

/-- The Legendre weight is the Jacobi weight with `α = β = 0`: `jacobiWeight 0 0` is the
constant function `1`. -/
theorem jacobiWeight_zero_zero : jacobiWeight 0 0 = fun _ ↦ 1 := by
  funext x
  simp [jacobiWeight]

end

end CAS.Continuum
