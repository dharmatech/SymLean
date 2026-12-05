/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import CAS.Continuum.Quadrature.Gaussian.Algebra

/-!
# Weighted polynomial integration

A weight on a set `S ⊆ ℝ` (`Weight S w`) is a function `w` such that `S` is an interval, finite or
infinite, with nonempty interior, every moment `x ^ k * w x` is integrable on `S`, `w ≥ 0` on `S`
and `w > 0` on the interior of `S`. Nothing more is assumed: `w` need not be continuous or bounded,
and `S` may be `[0, ∞)` or `ℝ`. `Weight.integral` is the linear functional `p ↦ ∫_S p w` on real
polynomials. It is positive on every nonzero polynomial that is nonnegative on the interior of `S`
(`Weight.integral_pos`), in particular on nonzero squares (`Weight.integral_square_pos`), which is
the hypothesis that the algebraic results of `Algebra` and `Orthogonal` need.

On a finite interval, `polynomialIntegral a b w hw` is the functional `p ↦ ∫_a^b p x * w x` for a
weight `w` continuous on the interval. When `a < b`, `w ≥ 0` on `[a, b]` and `w > 0` on `(a, b)`,
`w` is a weight on `[a, b]` (`Weight.of_continuousOn`, and `Weight.of_pos` for `w > 0` on `[a, b]`)
and `polynomialIntegral a b w hw` is its `Weight.integral` (`polynomialIntegral_eq_integral`).
`polynomialIntegral_square_pos_on_interior` and `polynomialIntegral_square_pos` follow.
`integral_gaussian_weight_pos` specializes `gaussian_weight_pos` to this functional: the
interpolatory weights of an orthogonal nodal polynomial are positive.

## Implementation notes

The positivity of `Weight.integral` uses neither continuity of `w` nor compactness: a nonzero
polynomial vanishes at finitely many points, so `p w > 0` on the interior of `S` off a null set,
and the interior has positive measure.

## References

The setting, a weight on a finite or infinite interval whose moments all exist, is that of
Szegő and of Gautschi.

* Gábor Szegő, *Orthogonal Polynomials*, 4th ed., Colloquium Publications 23, American
  Mathematical Society, Providence, 1975, <https://doi.org/10.1090/coll/023>.
* Walter Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University
  Press, Oxford, 2004, <https://doi.org/10.1093/oso/9780198506720.001.0001>.
-/

@[expose] public section

open Polynomial MeasureTheory Set

namespace CAS.Continuum

noncomputable section

/-- A weight `w` on a set `S ⊆ ℝ` for Gaussian quadrature: `S` is an interval, finite or infinite,
with nonempty interior, every moment `x ^ k * w x` is integrable on `S`, and `w` is nonnegative on
`S` and strictly positive on the interior of `S`. -/
structure Weight (S : Set ℝ) (w : ℝ → ℝ) : Prop where
  /-- `S` is an interval: it contains every point between two of its points. -/
  ordConnected : S.OrdConnected
  /-- The interior of `S` is nonempty, so `S` is more than a point. -/
  interior_nonempty : (interior S).Nonempty
  /-- Every moment `x ^ k * w x` is integrable on `S`. -/
  integrableOn : ∀ k : ℕ, IntegrableOn (fun x ↦ x ^ k * w x) S
  /-- The weight is nonnegative on `S`. -/
  nonneg : ∀ x ∈ S, 0 ≤ w x
  /-- The weight is strictly positive on the interior of `S`. -/
  pos : ∀ x ∈ interior S, 0 < w x

namespace Weight

variable {S : Set ℝ} {w : ℝ → ℝ}

/-- The set of a weight is convex, being an interval. -/
theorem convex (hw : Weight S w) : Convex ℝ S :=
  convex_iff_ordConnected.mpr hw.ordConnected

/-- The set of a weight is measurable, being an interval. -/
theorem measurableSet (hw : Weight S w) : MeasurableSet S :=
  hw.ordConnected.measurableSet

/-- `p x * w x` is integrable on `S` for every polynomial `p`, a combination of the moments. -/
theorem integrableOn_eval (hw : Weight S w) (p : ℝ[X]) :
    IntegrableOn (fun x ↦ p.eval x * w x) S := by
  simp_rw [eval_eq_sum_range, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun k _ ↦ (hw.integrableOn k).const_mul _

/-- The functional `p ↦ ∫_S p w` on `ℝ[X]`, linear in `p`. -/
def integral (hw : Weight S w) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in S, p.eval x * w x
  map_add' p q := by
    simp only [eval_add, add_mul]
    exact integral_add (hw.integrableOn_eval p) (hw.integrableOn_eval q)
  map_smul' c p := by
    simp only [eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact integral_const_mul c _

/-- `hw.integral p` is the integral `∫_S p(x) w(x) dx`. -/
@[simp]
theorem integral_apply (hw : Weight S w) (p : ℝ[X]) :
    hw.integral p = ∫ x in S, p.eval x * w x :=
  rfl

/-- A nonzero polynomial `p` that is nonnegative on the interior of `S` has `∫_S p w > 0`. By
continuity `p ≥ 0` on all of `S`, the closure of its interior, so `p w ≥ 0` on `S`; and `p w > 0`
on the interior of `S` minus the finitely many roots of `p`, a set of positive measure. -/
theorem integral_pos (hw : Weight S w) {p : ℝ[X]} (hp : p ≠ 0)
    (hnonneg : ∀ x ∈ interior S, 0 ≤ p.eval x) : 0 < hw.integral p := by
  have hclosure : S ⊆ closure (interior S) := by
    rw [hw.convex.closure_interior_eq_closure_of_nonempty_interior hw.interior_nonempty]
    exact subset_closure
  have hS (x : ℝ) (hx : x ∈ S) : 0 ≤ p.eval x * w x :=
    mul_nonneg (closure_minimal (t := {x | 0 ≤ p.eval x}) (fun x hx ↦ hnonneg x hx)
      (isClosed_le continuous_const p.continuous) (hclosure hx)) (hw.nonneg x hx)
  rw [integral_apply, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hw.measurableSet hS) (hw.integrableOn_eval p)]
  calc 0 < volume (interior S) := isOpen_interior.measure_pos volume hw.interior_nonempty
    _ = volume (interior S \ {x | p.IsRoot x}) :=
      (measure_sdiff_null ((finite_setOfPred_isRoot hp).measure_zero volume)).symm
    _ ≤ volume (Function.support (fun x ↦ p.eval x * w x) ∩ S) :=
      measure_mono fun x hx ↦ ⟨mul_ne_zero hx.2 (hw.pos x hx.1).ne', interior_subset hx.1⟩

/-- `∫_S p ^ 2 w > 0` for every polynomial `p ≠ 0`: `Weight.integral` is positive on nonzero
squares. -/
theorem integral_square_pos (hw : Weight S w) (p : ℝ[X]) (hp : p ≠ 0) :
    0 < hw.integral (p ^ 2) :=
  hw.integral_pos (pow_ne_zero 2 hp) fun x _ ↦ by
    rw [eval_pow]
    exact sq_nonneg _

/-- A function continuous on `[a, b]`, `a < b`, nonnegative on `[a, b]` and strictly positive on
`(a, b)` is a weight on `[a, b]`. -/
theorem of_continuousOn {a b : ℝ} (hab : a < b) (hw : ContinuousOn w (uIcc a b))
    (hnonneg : ∀ x ∈ Icc a b, 0 ≤ w x) (hpos : ∀ x ∈ Ioo a b, 0 < w x) :
    Weight (Icc a b) w where
  ordConnected := ordConnected_Icc
  interior_nonempty := by
    rw [interior_Icc]
    exact nonempty_Ioo.mpr hab
  integrableOn k := ((continuousOn_pow k).mul (by rwa [uIcc_of_le hab.le] at hw)).integrableOn_Icc
  nonneg := hnonneg
  pos := by
    rw [interior_Icc]
    exact hpos

/-- A function continuous and strictly positive on `[a, b]`, `a < b`, is a weight on `[a, b]`. -/
theorem of_pos {a b : ℝ} (hab : a < b) (hw : ContinuousOn w (uIcc a b))
    (hpos : ∀ x ∈ Icc a b, 0 < w x) : Weight (Icc a b) w :=
  of_continuousOn hab hw (fun x hx ↦ (hpos x hx).le) fun x hx ↦ hpos x (Ioo_subset_Icc_self hx)

end Weight

/-- The functional `p ↦ ∫_a^b p x * w x` on `ℝ[X]`, linear in `p`. -/
def polynomialIntegral (a b : ℝ) (w : ℝ → ℝ)
    (hw : ContinuousOn w (uIcc a b)) : ℝ[X] →ₗ[ℝ] ℝ where
  toFun p := ∫ x in a..b, p.eval x * w x
  map_add' p q := by
    simp only [Polynomial.eval_add, add_mul]
    exact intervalIntegral.integral_add
      (p.continuous.continuousOn.mul hw).intervalIntegrable
      (q.continuous.continuousOn.mul hw).intervalIntegrable
  map_smul' c p := by
    simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact intervalIntegral.integral_const_mul c _

/-- For `a ≤ b`, `polynomialIntegral a b w hw` is `Weight.integral` for any weight `w` on `[a, b]`:
the interval integral over `a..b` is the integral over `[a, b]`. -/
theorem polynomialIntegral_eq_integral {a b : ℝ} (hab : a ≤ b) {w : ℝ → ℝ}
    {hw : ContinuousOn w (uIcc a b)} (hw' : Weight (Icc a b) w) :
    polynomialIntegral a b w hw = hw'.integral :=
  LinearMap.ext fun p ↦ by
    change (∫ x in a..b, p.eval x * w x) = ∫ x in Icc a b, p.eval x * w x
    rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

/-- The integral of `p ^ 2` against `w` over `[a, b]` is strictly positive for `p ≠ 0` when
`w` is nonnegative on `[a, b]` and strictly positive on the open interval `(a, b)`. This is
`Weight.integral_square_pos` for the weight `Weight.of_continuousOn`. -/
theorem polynomialIntegral_square_pos_on_interior {a b : ℝ} (hab : a < b)
    (w : ℝ → ℝ) (hw : ContinuousOn w (uIcc a b))
    (hw0 : ∀ x ∈ Icc a b, 0 ≤ w x)
    (hwpos : ∀ x ∈ Ioo a b, 0 < w x)
    (p : ℝ[X]) (hp : p ≠ 0) :
    0 < polynomialIntegral a b w hw (p ^ 2) := by
  have hw' := Weight.of_continuousOn hab hw hw0 hwpos
  rw [polynomialIntegral_eq_integral hab.le hw']
  exact hw'.integral_square_pos p hp

/-- The integral of `p ^ 2` against `w` over `[a, b]` is strictly positive when `a < b`, `w`
is continuous and strictly positive on `[a, b]`, and `p ≠ 0`. -/
theorem polynomialIntegral_square_pos {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (uIcc a b)) (hwpos : ∀ x ∈ Icc a b, 0 < w x)
    (p : ℝ[X]) (hp : p ≠ 0) :
    0 < polynomialIntegral a b w hw (p ^ 2) :=
  polynomialIntegral_square_pos_on_interior hab w hw (fun x hx ↦ (hwpos x hx).le)
    (fun x hx ↦ hwpos x (Ioo_subset_Icc_self hx)) p hp

/-- The Christoffel numbers for a continuous strictly positive weight on `[a, b]` are
positive, provided the nodal polynomial is orthogonal to every polynomial of degree below
`n`. Specializes `gaussian_weight_pos`. -/
theorem integral_gaussian_weight_pos {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (uIcc a b)) (hwpos : ∀ x ∈ Icc a b, 0 < w x)
    {n : ℕ} (hn : 0 < n) (nodes : Fin n → ℝ) (hnodes : Function.Injective nodes)
    (horth : ∀ q : ℝ[X], q.natDegree < n →
      polynomialIntegral a b w hw (Lagrange.nodal Finset.univ nodes * q) = 0)
    (i : Fin n) :
    0 < interpolatoryWeight (polynomialIntegral a b w hw) nodes i :=
  gaussian_weight_pos hn _ nodes hnodes horth (polynomialIntegral_square_pos hab w hw hwpos) i

end
end CAS.Continuum
