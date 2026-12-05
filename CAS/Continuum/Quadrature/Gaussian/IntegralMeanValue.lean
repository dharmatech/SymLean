/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Continuum.Quadrature.Gaussian.Integral

/-!
# A mean-value principle for integrated remainder formulas

Suppose `r x = d y * φ x` on an interval `S`, finite or infinite, where the point `y = y x ∈ S`
may depend on `x`, with `d` continuous on `S`, `r` and `φ` integrable on `S`, `φ ≥ 0` and
`∫_S φ > 0`. Then `∫_S r = d ξ * ∫_S φ` for a single `ξ ∈ S`
(`setIntegral_eq_value_mul_of_pointwise_image`). Neither `d` nor `S` need be bounded: if `d` were
below the ratio `c = ∫ r / ∫ φ` on all of `S`, then `c φ - r = (c - d y) φ` would be nonnegative
on `S` and positive where `φ` is, so `∫ (c φ - r) > 0`, while it is `0`; likewise `d` is not
above `c` on all of `S`, and the intermediate value theorem supplies `ξ`. The pointwise choice
`x ↦ y x` need not be measurable. `integral_eq_value_mul_of_pointwise_image` is the case of
`[a, b]` with interval integrals. `Remainder` uses this to pass from the pointwise Hermite
remainder to the integrated Gaussian remainder.

## References

* Josef Stoer and Roland Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Texts in Applied
  Mathematics 12, Springer, New York, 2002, <https://doi.org/10.1007/978-0-387-21738-3>. §3.6, where
  the mean value theorem for integrals turns the pointwise Hermite remainder into the Gaussian one.
-/

@[expose] public section

namespace CAS.Continuum

open Set MeasureTheory

/-- If at each `x ∈ S` there is `y ∈ S` with `r x = d y * φ x`, then `∫_S r = d ξ * ∫_S φ` for a
single `ξ ∈ S`. Requires `S` preconnected and measurable, `r` and `φ` integrable on `S`, `d`
continuous on `S`, `φ ≥ 0` on `S` and `∫_S φ > 0`; `S` and `d` need not be bounded. For each sign
`σ = ±1`, `σ (c - d y) > 0` for all `y ∈ S`, with `c = ∫ r / ∫ φ`, would make `σ (c φ - r)`
nonnegative on `S` and positive where `φ` is, so its integral, which is `0`, would be positive.
The intermediate value theorem then picks `ξ`. -/
theorem setIntegral_eq_value_mul_of_pointwise_image {S : Set ℝ} (hS : IsPreconnected S)
    (hSm : MeasurableSet S) {r φ d : ℝ → ℝ} (hr : IntegrableOn r S) (hφ : IntegrableOn φ S)
    (hd : ContinuousOn d S) (hφnonneg : ∀ x ∈ S, 0 ≤ φ x) (hφpos : 0 < ∫ x in S, φ x)
    (himage : ∀ x ∈ S, ∃ y ∈ S, r x = d y * φ x) :
    ∃ ξ ∈ S, (∫ x in S, r x) = d ξ * ∫ x in S, φ x := by
  set c := (∫ x in S, r x) / ∫ x in S, φ x
  have hc : c * (∫ x in S, φ x) = ∫ x in S, r x := div_mul_cancel₀ _ hφpos.ne'
  have hsupport : 0 < volume (Function.support φ ∩ S) :=
    (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hSm hφnonneg) hφ).mp
      hφpos
  have hsign (σ : ℝ) : ¬ ∀ y ∈ S, 0 < σ * (c - d y) := by
    intro h
    have hpoint (x : ℝ) (hx : x ∈ S) :
        ∃ y ∈ S, σ * (c * φ x - r x) = σ * (c - d y) * φ x := by
      obtain ⟨y, hy, hrx⟩ := himage x hx
      exact ⟨y, hy, by rw [hrx]; ring⟩
    have hnonneg (x : ℝ) (hx : x ∈ S) : 0 ≤ σ * (c * φ x - r x) := by
      obtain ⟨y, hy, he⟩ := hpoint x hx
      rw [he]
      exact mul_nonneg (h y hy).le (hφnonneg x hx)
    have hpos := (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hSm hnonneg)
      (((hφ.const_mul c).sub hr).const_mul σ)).mpr <| hsupport.trans_le <| measure_mono
        fun x ⟨hφx, hx⟩ ↦ ⟨by
          obtain ⟨y, hy, he⟩ := hpoint x hx
          change σ * (c * φ x - r x) ≠ 0
          rw [he]
          exact mul_ne_zero (h y hy).ne' hφx, hx⟩
    rw [integral_const_mul, integral_sub (hφ.const_mul c) hr, integral_const_mul, hc, sub_self,
      mul_zero] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨y₁, hy₁, h₁⟩ : ∃ y ∈ S, d y ≤ c := by
    by_contra! h
    exact hsign (-1) fun y hy ↦ by linarith [h y hy]
  obtain ⟨y₂, hy₂, h₂⟩ : ∃ y ∈ S, c ≤ d y := by
    by_contra! h
    exact hsign 1 fun y hy ↦ by linarith [h y hy]
  obtain ⟨ξ, hξ, hdξ⟩ := hS.intermediate_value hy₁ hy₂ hd ⟨h₁, h₂⟩
  exact ⟨ξ, hξ, by rw [hdξ, hc]⟩

/-- If at each `x ∈ [a, b]` there is `y ∈ [a, b]` with `r x = d y * φ x`, then
`∫ r = d ξ * ∫ φ` for a single `ξ ∈ [a, b]`. Requires `a < b`, `r` and `φ` integrable on
`[a, b]`, `d` continuous on `[a, b]`, `φ ≥ 0` there and `∫ φ > 0`. This is
`setIntegral_eq_value_mul_of_pointwise_image` on `[a, b]`. -/
theorem integral_eq_value_mul_of_pointwise_image {a b : ℝ} (hab : a < b)
    {r φ d : ℝ → ℝ}
    (hr : IntervalIntegrable r volume a b)
    (hφ : IntervalIntegrable φ volume a b)
    (hd : ContinuousOn d (Icc a b))
    (hφnonneg : ∀ x ∈ Icc a b, 0 ≤ φ x)
    (hφpos : 0 < ∫ x in a..b, φ x)
    (himage : ∀ x ∈ Icc a b, ∃ y ∈ Icc a b, r x = d y * φ x) :
    ∃ ξ ∈ Icc a b, (∫ x in a..b, r x) = d ξ * ∫ x in a..b, φ x := by
  simp only [intervalIntegral.integral_of_le hab.le, ← integral_Icc_eq_integral_Ioc] at hφpos ⊢
  exact setIntegral_eq_value_mul_of_pointwise_image isPreconnected_Icc measurableSet_Icc
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hr)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hφ) hd hφnonneg hφpos himage

end CAS.Continuum
