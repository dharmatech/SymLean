/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.FieldTheory.Perfect
public import CAS.Continuum.Quadrature.Gaussian.Orthogonal

/-!
# Roots of orthogonal polynomials

Let `w` be a weight on an interval `S`, finite or infinite (`Weight`), and let `p ≠ 0` be
orthogonal to every polynomial of lower degree for `p ↦ ∫_S p w`. Every nonconstant factor `q` of
`p` has a root in the interior of `S` (`Weight.orthogonal_factor_has_root`): if not, `q` has
constant sign there, and writing `p = q * r` the integral of `p * r = q * r ^ 2` against `w` is
nonzero (`Weight.integral_mul_square_ne_zero`), contradicting orthogonality. Positivity of squares
rules out repeated factors in the same way (`orthogonal_squarefree`). Hence `p` splits over `ℝ`
(`Weight.orthogonal_splits`) and has `deg p` distinct roots, all in the interior of `S`
(`Weight.orthogonal_root_mem_interior`), since each root `x` is the root of the factor `X - x`.

For a weight continuous and strictly positive on `[a, b]`, `a < b`, these are
`polynomialIntegral_mul_square_ne_zero`, `orthogonal_factor_has_root`, `orthogonal_splits` and
`orthogonal_root_mem_Ioo`, stated for `polynomialIntegral a b w hw`.

## References

* Gábor Szegő, *Orthogonal Polynomials*, 4th ed., Colloquium Publications 23, American
  Mathematical Society, Providence, 1975, <https://doi.org/10.1090/coll/023>.
-/

@[expose] public section

namespace CAS.Continuum

open Polynomial MeasureTheory Set

noncomputable section

/-- A function continuous on a preconnected set `s` with no zero on `s` is either positive
throughout `s` or negative throughout, by the intermediate value theorem. -/
theorem constant_sign_of_no_zero_on {s : Set ℝ} {f : ℝ → ℝ} (hs : IsPreconnected s)
    (hf : ContinuousOn f s) (hn : ∀ x ∈ s, f x ≠ 0) :
    (∀ x ∈ s, 0 < f x) ∨ (∀ x ∈ s, f x < 0) := by
  by_contra! h
  obtain ⟨⟨x, hx, hfx⟩, ⟨y, hy, hfy⟩⟩ := h
  obtain ⟨z, hz, hfz⟩ := hs.intermediate_value hx hy hf ⟨hfx, hfy⟩
  exact hn z hz hfz

/-- A continuous function with no zero on `[a, b]` is either positive throughout or negative
throughout, by the intermediate value theorem. -/
theorem constant_sign_of_no_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : Continuous f) (hn : ∀ x ∈ Icc a b, f x ≠ 0) :
    (∀ x ∈ Icc a b, 0 < f x) ∨ (∀ x ∈ Icc a b, f x < 0) :=
  constant_sign_of_no_zero_on isPreconnected_Icc hf.continuousOn hn

/-- A polynomial `p ≠ 0` orthogonal to all polynomials of lower degree, for a functional
positive on nonzero squares, is squarefree. If `p = q ^ 2 * r` with `q` nonconstant then
`L ((q * r) ^ 2) = L (p * r) = 0`, contradicting positivity. -/
theorem orthogonal_squarefree (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hpositive : ∀ q : ℝ[X], q ≠ 0 → 0 < L (q ^ 2))
    (p : ℝ[X]) (hp : p ≠ 0)
    (horth : ∀ r : ℝ[X], r.degree < p.degree → L (p * r) = 0) :
    Squarefree p := by
  intro q ⟨r, hpr⟩
  by_contra hunit
  have hq0 : q ≠ 0 := by intro h; simp [hpr, h] at hp
  have hr : r ≠ 0 := by intro h; simp [hpr, h] at hp
  have hqpos : 0 < q.natDegree := Nat.pos_of_ne_zero fun h ↦ hunit
    (isUnit_iff_degree_eq_zero.mpr (by exact_mod_cast (degree_eq_iff_natDegree_eq hq0).2 h))
  have hdegree : r.degree < p.degree := by
    rw [hpr, degree_mul, degree_mul,
      degree_eq_natDegree hq0, degree_eq_natDegree hr]
    exact_mod_cast (show r.natDegree < q.natDegree + q.natDegree + r.natDegree by omega)
  have h := hpositive (q * r) (mul_ne_zero hq0 hr)
  rw [show (q * r) ^ 2 = p * r by linear_combination -r * hpr, horth r hdegree] at h
  exact lt_irrefl 0 h

namespace Weight

variable {S : Set ℝ} {w : ℝ → ℝ}

/-- If `q` has no root in the interior of `S` and `r ≠ 0`, then `∫_S q r ^ 2 w ≠ 0`. The interior
is an interval, so `q` has constant sign there, and `q r ^ 2` or `-q r ^ 2` is a nonzero
polynomial nonnegative there, with positive integral by `Weight.integral_pos`. -/
theorem integral_mul_square_ne_zero (hw : Weight S w) {q r : ℝ[X]}
    (hq : ∀ x ∈ interior S, q.eval x ≠ 0) (hr : r ≠ 0) :
    hw.integral (q * r ^ 2) ≠ 0 := by
  have hpos (s : ℝ[X]) (hs : ∀ x ∈ interior S, 0 < s.eval x) : 0 < hw.integral (s * r ^ 2) := by
    obtain ⟨x, hx⟩ := hw.interior_nonempty
    have hs0 : s ≠ 0 := by
      rintro rfl
      simpa using hs x hx
    refine hw.integral_pos (mul_ne_zero hs0 (pow_ne_zero 2 hr)) fun y hy ↦ ?_
    rw [eval_mul, eval_pow]
    exact mul_nonneg (hs y hy).le (sq_nonneg _)
  rcases constant_sign_of_no_zero_on hw.convex.interior.isPreconnected q.continuous.continuousOn hq
    with hqpos | hqneg
  · exact (hpos q hqpos).ne'
  · have h := hpos (-q) fun x hx ↦ by simpa using hqneg x hx
    rw [neg_mul, map_neg] at h
    exact (neg_pos.mp h).ne

/-- Every nonconstant divisor `q` of an orthogonal polynomial `p` has a root in the interior of
`S`. Write `p = q * r`, so `deg r < deg p` and orthogonality gives `∫ p r w = ∫ q r ^ 2 w = 0`,
which `integral_mul_square_ne_zero` forbids if `q` has no root there. -/
theorem orthogonal_factor_has_root (hw : Weight S w) (p : ℝ[X]) (hp : p ≠ 0)
    (horth : ∀ r : ℝ[X], r.degree < p.degree → hw.integral (p * r) = 0)
    (q : ℝ[X]) (hq : 0 < q.natDegree) (hqp : q ∣ p) :
    ∃ x ∈ interior S, q.eval x = 0 := by
  obtain ⟨r, hpr⟩ := hqp
  have hq0 : q ≠ 0 := by rintro rfl; simp at hq
  have hr : r ≠ 0 := by intro h; simp [hpr, h] at hp
  have hdegree : r.degree < p.degree := by
    rw [hpr, degree_mul, degree_eq_natDegree hr, degree_eq_natDegree hq0]
    exact_mod_cast (show r.natDegree < q.natDegree + r.natDegree by omega)
  by_contra! hn
  apply hw.integral_mul_square_ne_zero hn hr
  rw [← horth r hdegree, hpr]
  congr 1
  ring

/-- An orthogonal polynomial for a weight splits over `ℝ`. Every irreducible factor has a root by
`orthogonal_factor_has_root`, hence has degree one. -/
theorem orthogonal_splits (hw : Weight S w) (p : ℝ[X]) (hp : p ≠ 0)
    (horth : ∀ r : ℝ[X], r.degree < p.degree → hw.integral (p * r) = 0) :
    p.Splits := by
  have hfactor : ∀ q : ℝ[X], q ∣ p → q.Splits := by
    intro q
    induction q using WfDvdMonoid.induction_on_irreducible with
    | zero => exact fun h ↦ (hp (zero_dvd_iff.mp h)).elim
    | unit q hq =>
      exact fun _ ↦ Splits.of_degree_le_one ((degree_eq_zero_of_isUnit hq).trans_le zero_le_one)
    | mul q i _hi0 hi ih =>
      intro hd
      have hip : i ∣ p := (dvd_mul_right i q).trans hd
      obtain ⟨x, _, hx⟩ := hw.orthogonal_factor_has_root p hp horth i hi.natDegree_pos hip
      exact (Splits.of_degree_eq_one
        (degree_eq_one_of_irreducible_of_root hi hx)).mul
        (ih ((dvd_mul_left q i).trans hd))
  exact hfactor p dvd_rfl

/-- Every root of an orthogonal polynomial for a weight on `S` lies in the interior of `S`: a root
`x` is the only root of the factor `X - x`, which has a root there by
`orthogonal_factor_has_root`. -/
theorem orthogonal_root_mem_interior (hw : Weight S w) (p : ℝ[X]) (hp : p ≠ 0)
    (horth : ∀ r : ℝ[X], r.degree < p.degree → hw.integral (p * r) = 0)
    {x : ℝ} (hx : p.IsRoot x) :
    x ∈ interior S := by
  obtain ⟨y, hy, hyx⟩ := hw.orthogonal_factor_has_root p hp horth (X - C x) (by simp)
    (dvd_iff_isRoot.mpr hx)
  obtain rfl : x = y := (sub_eq_zero.mp (by simpa using hyx)).symm
  exact hy

end Weight

/-- If `q` has no zero on `[a, b]` and `r ≠ 0`, the integral of `q * r ^ 2` against a
continuous positive weight is nonzero. This is `Weight.integral_mul_square_ne_zero` for the weight
`Weight.of_pos` on `[a, b]`. -/
theorem polynomialIntegral_mul_square_ne_zero {a b : ℝ} (hab : a < b)
    (w : ℝ → ℝ) (hw : ContinuousOn w (uIcc a b))
    (hwpos : ∀ x ∈ Icc a b, 0 < w x)
    (q r : ℝ[X]) (hq : ∀ x ∈ Icc a b, q.eval x ≠ 0) (hr : r ≠ 0) :
    polynomialIntegral a b w hw (q * r ^ 2) ≠ 0 := by
  have hw' := Weight.of_pos hab hw hwpos
  rw [polynomialIntegral_eq_integral hab.le hw']
  exact hw'.integral_mul_square_ne_zero (fun x hx ↦ hq x (interior_subset hx)) hr

/-- Every nonconstant divisor `q` of an orthogonal polynomial `p` for a continuous positive weight
on `[a, b]` has a root in `[a, b]`, by `Weight.orthogonal_factor_has_root`. -/
theorem orthogonal_factor_has_root {a b : ℝ} (hab : a < b)
    (w : ℝ → ℝ) (hw : ContinuousOn w (uIcc a b))
    (hwpos : ∀ x ∈ Icc a b, 0 < w x)
    (p : ℝ[X]) (hp : p ≠ 0)
    (horth : ∀ r : ℝ[X], r.degree < p.degree →
      polynomialIntegral a b w hw (p * r) = 0)
    (q : ℝ[X]) (hq : 0 < q.natDegree) (hqp : q ∣ p) :
    ∃ x ∈ Icc a b, q.eval x = 0 := by
  have hw' := Weight.of_pos hab hw hwpos
  rw [polynomialIntegral_eq_integral hab.le hw'] at horth
  obtain ⟨x, hx, hqx⟩ := hw'.orthogonal_factor_has_root p hp horth q hq hqp
  exact ⟨x, interior_subset hx, hqx⟩

/-- An orthogonal polynomial for a continuous positive weight on `[a, b]` splits over `ℝ`, by
`Weight.orthogonal_splits`. -/
theorem orthogonal_splits {a b : ℝ} (hab : a < b)
    (w : ℝ → ℝ) (hw : ContinuousOn w (uIcc a b))
    (hwpos : ∀ x ∈ Icc a b, 0 < w x)
    (p : ℝ[X]) (hp : p ≠ 0)
    (horth : ∀ r : ℝ[X], r.degree < p.degree →
      polynomialIntegral a b w hw (p * r) = 0) :
    p.Splits := by
  have hw' := Weight.of_pos hab hw hwpos
  rw [polynomialIntegral_eq_integral hab.le hw'] at horth
  exact hw'.orthogonal_splits p hp horth

/-- Every root of an orthogonal polynomial for a continuous positive weight lies in the open
interval `(a, b)`, the interior of `[a, b]`, by `Weight.orthogonal_root_mem_interior`. -/
theorem orthogonal_root_mem_Ioo {a b : ℝ} (hab : a < b)
    (w : ℝ → ℝ) (hw : ContinuousOn w (uIcc a b))
    (hwpos : ∀ x ∈ Icc a b, 0 < w x)
    (p : ℝ[X]) (hp : p ≠ 0)
    (horth : ∀ r : ℝ[X], r.degree < p.degree →
      polynomialIntegral a b w hw (p * r) = 0)
    {x : ℝ} (hx : p.IsRoot x) :
    x ∈ Ioo a b := by
  have hw' := Weight.of_pos hab hw hwpos
  rw [polynomialIntegral_eq_integral hab.le hw'] at horth
  simpa only [interior_Icc] using hw'.orthogonal_root_mem_interior p hp horth hx

end
end CAS.Continuum
