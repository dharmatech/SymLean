/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Pochhammer symbols for the classical polynomials

The Laguerre, Jacobi and Gegenbauer polynomials have coefficients built from Pochhammer symbols
`(a)ₘ = a (a + 1) ⋯ (a + m - 1)`, which we write with Mathlib's `(ascPochhammer K m).eval a`.
The commands evaluate these coefficients at rational parameters, in the kernel and in compiled
code, and `ascPochhammerRat` computes `(a)ₘ` in `ℚ` by a recursion that both evaluate, as
`chooseRat` does for the binomial coefficients of the Legendre polynomials.

## Main results

* `ascPochhammerRat_eq`: `ascPochhammerRat a m = (ascPochhammer ℚ m).eval a`.
* `ascPochhammer_eval_ratCast`: in a division ring of characteristic zero, `(a)ₘ` at a rational
  `a` is the cast of its value in `ℚ`.
* `coeff_sum_range_C_mul_X_pow`: the coefficients of `∑ k ≤ n, c k X ^ k`.
-/

@[expose] public section

namespace CAS.Analysis.SpecialFunctions

open _root_.Polynomial Finset Nat

/-- The Pochhammer symbol `(a)ₘ = a (a + 1) ⋯ (a + m - 1)` in `ℚ`, by the recursion
`(a)ₘ₊₁ = (a)ₘ (a + m)`, which the kernel and compiled code evaluate. -/
def ascPochhammerRat (a : ℚ) : ℕ → ℚ
  | 0 => 1
  | m + 1 => ascPochhammerRat a m * (a + m)

/-- `ascPochhammerRat a m` is Mathlib's Pochhammer symbol `(ascPochhammer ℚ m).eval a`, for every
`a` and `m`. -/
theorem ascPochhammerRat_eq (a : ℚ) (m : ℕ) :
    ascPochhammerRat a m = (ascPochhammer ℚ m).eval a := by
  induction m with
  | zero => simp [ascPochhammerRat]
  | succ m ih => rw [ascPochhammerRat, ih, ascPochhammer_succ_eval]

/-- In a division ring `L` of characteristic zero, the Pochhammer symbol `(a)ₘ` at a rational `a`
is the cast of its value in `ℚ`. -/
theorem ascPochhammer_eval_ratCast {L : Type*} [DivisionRing L] [CharZero L] (m : ℕ) (a : ℚ) :
    (ascPochhammer L m).eval (a : L) = (((ascPochhammer ℚ m).eval a : ℚ) : L) := by
  rw [← ascPochhammer_map (Rat.castHom L), eval_map, ← Rat.coe_castHom, eval₂_at_apply]

/-- The coefficient of `X ^ ℓ` in `∑ k ≤ n, c k X ^ k` is `c ℓ` for `ℓ ≤ n` and `0` beyond, in
every semiring. -/
theorem coeff_sum_range_C_mul_X_pow {R : Type*} [Semiring R] (n : ℕ) (c : ℕ → R) (ℓ : ℕ) :
    (∑ k ∈ range (n + 1), C (c k) * X ^ k).coeff ℓ = if ℓ ≤ n then c ℓ else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

end CAS.Analysis.SpecialFunctions
