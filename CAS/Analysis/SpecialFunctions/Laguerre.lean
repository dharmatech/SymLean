/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.SpecialFunctions.Pochhammer
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Factorial.Cast
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# Laguerre polynomials

The generalized Laguerre polynomial `L_n^(α)` over a field `K`, for any parameter `α : K`, is
defined by the three-term recurrence `L₀ = 1`, `L₁ = α + 1 - X` and
`(n + 2) L_{n+2} = (2n + 3 + α - X) L_{n+1} - (n + 1 + α) L_n`. The plain Laguerre polynomials are
`L_n = L_n^(0)`. In characteristic zero, the coefficient of `X ^ k` is
`(-1)ᵏ (α + k + 1)_{n-k} / ((n - k)! k!)`, the explicit representation
`L_n^(α) (x) = ∑ k ≤ n, C(n + α, n - k) (-x)ᵏ / k!`, so `L_n^(α)` has degree `n`, leading
coefficient `(-1)ⁿ / n!` and the value `(α + 1)_n / n!` at `0`.

## Main definitions

* `laguerre n α`: the Laguerre polynomial `L_n^(α)` in `K[X]`.
* `laguerreCoeff n α k`: the coefficient `(-1)ᵏ (α + k + 1)_{n-k} / ((n - k)! k!)` of `X ^ k`.

## Main results

* `laguerre_add_two`: the three-term recurrence, in every field of characteristic zero.
* `coeff_laguerre`, `laguerre_eq_sum`, `laguerre_eval`: the explicit representation.
* `natDegree_laguerre`, `leadingCoeff_laguerre`: degree `n` and leading coefficient `(-1)ⁿ / n!`.
* `laguerre_eval_zero`, `laguerre_zero_eval_zero`: `L_n^(α) (0) = (α + 1)_n / n!`, and
  `L_n (0) = 1`.
* `laguerre_eval_of_ratCast`: the expansion at a rational parameter, with coefficients cast from
  `ℚ`, which the commands evaluate in the kernel.

## References

* NIST Digital Library of Mathematical Functions, §18.9 Recurrence Relations and Derivatives,
  Version 1.2.8 (2026-09-15), <https://dlmf.nist.gov/18.9>. The recurrence (18.9.1) with the
  Laguerre entries of Table 18.9.1 defines `laguerre`.
* NIST Digital Library of Mathematical Functions, §18.5 Explicit Representations, Version 1.2.8
  (2026-09-15), <https://dlmf.nist.gov/18.5>. (18.5.12) is `laguerre_eval`.
* NIST Digital Library of Mathematical Functions, §18.3 Definitions, Version 1.2.8 (2026-09-15),
  <https://dlmf.nist.gov/18.3>. Table 18.3.1 for the leading coefficient.
* NIST Digital Library of Mathematical Functions, §18.6 Symmetry, Special Values, and Limits to
  Monomials, Version 1.2.8 (2026-09-15), <https://dlmf.nist.gov/18.6>. (18.6.1) is
  `laguerre_eval_zero`.
-/

@[expose] public noncomputable section

namespace CAS.Analysis.SpecialFunctions

open _root_.Polynomial Finset Nat

variable {K : Type*} [Field K]

/-- The generalized Laguerre polynomial `L_n^(α)`: `L₀ = 1`, `L₁ = α + 1 - X` and
`L_{n+2} = ((2n + 3 + α - X) L_{n+1} - (n + 1 + α) L_n) / (n + 2)`. -/
def laguerre : ℕ → K → K[X]
  | 0, _ => 1
  | 1, α => C (α + 1) - X
  | n + 2, α => C (((n : K) + 2)⁻¹) *
      ((C (2 * n + 3 + α) - X) * laguerre (n + 1) α - C (n + 1 + α) * laguerre n α)

/-- The coefficient `(-1)ᵏ (α + k + 1)_{n-k} / ((n - k)! k!)` of `X ^ k` in `L_n^(α)`, for
`k ≤ n`; it is `(-1)ᵏ C(n + α, n - k) / k!`. -/
def laguerreCoeff (n : ℕ) (α : K) (k : ℕ) : K :=
  (-1) ^ k * (ascPochhammer K (n - k)).eval (α + k + 1) / ((n - k)! * k !)

/-- `L₀^(α) = 1`. -/
@[simp] theorem laguerre_zero (α : K) : laguerre 0 α = 1 := rfl

/-- `L₁^(α) = α + 1 - X`. -/
theorem laguerre_one (α : K) : laguerre 1 α = C (α + 1) - X := rfl

/-- The three-term recurrence `(n + 2) L_{n+2} = (2n + 3 + α - X) L_{n+1} - (n + 1 + α) L_n`, in
every field of characteristic zero. -/
theorem laguerre_add_two [CharZero K] (n : ℕ) (α : K) :
    C ((n : K) + 2) * laguerre (n + 2) α =
      (C (2 * n + 3 + α) - X) * laguerre (n + 1) α - C (n + 1 + α) * laguerre n α := by
  have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at h
  rw [laguerre, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1, one_mul]

/-- `laguerreCoeff n α k` with `n - k` written as `r`. -/
theorem laguerreCoeff_of_eq {n k r : ℕ} (h : n = k + r) (α : K) :
    laguerreCoeff n α k = (-1) ^ k * (ascPochhammer K r).eval (α + k + 1) / (r ! * k !) := by
  rw [laguerreCoeff, show n - k = r by omega]

/-- The coefficients satisfy the recurrence of `laguerre_add_two`, coefficient by coefficient. -/
private theorem laguerreCoeff_rec [CharZero K] (n : ℕ) (α : K) (k : ℕ) :
    ((n : K) + 2) * (if k ≤ n + 2 then laguerreCoeff (n + 2) α k else 0) =
      (2 * n + 3 + α) * (if k ≤ n + 1 then laguerreCoeff (n + 1) α k else 0) -
        (match k with | 0 => 0 | j + 1 => if j ≤ n + 1 then laguerreCoeff (n + 1) α j else 0) -
        (n + 1 + α) * (if k ≤ n then laguerreCoeff n α k else 0) := by
  have hs (m : ℕ) : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  rcases k with _ | j
  · simp only [Nat.zero_le, ite_true, laguerreCoeff, Nat.sub_zero, CharP.cast_eq_zero, add_zero,
      pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one, sub_zero]
    rw [show n + 2 = (n + 1) + 1 from rfl, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      Nat.factorial_succ, Nat.factorial_succ]
    have h1 := hs n
    have h2 : (n : K) + 1 + 1 ≠ 0 := by exact_mod_cast hs (n + 1)
    push_cast
    field_simp
    ring
  · rcases lt_or_ge (n + 1) j with h | h
    · simp [show ¬ j + 1 ≤ n + 2 by omega, show ¬ j ≤ n + 1 by omega,
        show ¬ j + 1 ≤ n + 1 by omega, show ¬ j + 1 ≤ n by omega]
    obtain ⟨m, rfl⟩ | rfl | rfl : (∃ m, n = j + 1 + m) ∨ j = n ∨ j = n + 1 := by
      rcases lt_or_ge j n with h' | h'
      · exact .inl ⟨n - j - 1, by omega⟩
      · omega
    · simp only [show j + 1 ≤ j + 1 + m + 2 by omega, show j + 1 ≤ j + 1 + m + 1 by omega,
        show j ≤ j + 1 + m + 1 by omega, show j + 1 ≤ j + 1 + m by omega, ite_true]
      rw [laguerreCoeff_of_eq (r := m + 2) (by omega), laguerreCoeff_of_eq (r := m + 1) (by omega),
        laguerreCoeff_of_eq (r := m + 2) (by omega), laguerreCoeff_of_eq (r := m) (by omega)]
      set a : K := α + ((j + 1 : ℕ) : K) + 1 with ha
      have hP : (ascPochhammer K (m + 2)).eval (α + (j : K) + 1) =
          (α + j + 1) * ((ascPochhammer K m).eval a * (a + m)) := by
        rw [ascPochhammer_succ_eval, ← ascPochhammer_eval_succ,
          show α + (j : K) + 1 + 1 = a by rw [ha]; push_cast; ring, ascPochhammer_succ_eval]
      rw [hP]
      simp only [ascPochhammer_succ_eval]
      generalize (ascPochhammer K m).eval a = A
      rw [ha]
      have := hs m
      have := hs (m + 1)
      have := hs j
      simp only [Nat.factorial_succ]
      push_cast at *
      field_simp
      ring
    · simp only [show j + 1 ≤ j + 2 by omega, show j + 1 ≤ j + 1 by omega,
        show j ≤ j + 1 by omega, show ¬ j + 1 ≤ j by omega, ite_true, ite_false]
      rw [laguerreCoeff_of_eq (r := 1) (by omega), laguerreCoeff_of_eq (r := 0) (by omega),
        laguerreCoeff_of_eq (r := 1) (by omega)]
      have := hs j
      simp only [ascPochhammer_one, ascPochhammer_zero, eval_X, eval_one, Nat.factorial_succ,
        Nat.factorial_zero, pow_succ]
      push_cast at *
      field_simp
      ring
    · simp only [show n + 1 + 1 ≤ n + 2 by omega, show ¬ n + 1 + 1 ≤ n + 1 by omega,
        show n + 1 ≤ n + 1 by omega, show ¬ n + 1 + 1 ≤ n by omega, ite_true, ite_false]
      rw [laguerreCoeff_of_eq (r := 0) (by omega), laguerreCoeff_of_eq (r := 0) (by omega)]
      have := hs n
      have := hs (n + 1)
      simp only [ascPochhammer_zero, eval_one, Nat.factorial_succ, Nat.factorial_zero, pow_succ]
      push_cast at *
      field_simp
      ring

/-- In characteristic zero, the coefficient of `X ^ k` in `L_n^(α)` is `laguerreCoeff n α k` for
`k ≤ n` and `0` for `k > n`. -/
theorem coeff_laguerre [CharZero K] : ∀ (n : ℕ) (α : K) (k : ℕ),
    (laguerre n α).coeff k = if k ≤ n then laguerreCoeff n α k else 0
  | 0, α, k => by
    rcases k with _ | k
    · simp [laguerre, laguerreCoeff]
    · simp [laguerre, coeff_one]
  | 1, α, k => by
    rw [laguerre_one]
    rcases k with _ | _ | k
    · simp [laguerreCoeff]
    · simp [laguerreCoeff, coeff_one]
    · simp [coeff_X, coeff_one]
  | n + 2, α, k => by
    have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h
    have hrec := laguerreCoeff_rec n α k
    rw [laguerre, coeff_C_mul, coeff_sub, coeff_C_mul, sub_mul, coeff_sub, coeff_C_mul,
      coeff_laguerre (n + 1) α k, coeff_laguerre n α k]
    rw [inv_mul_eq_iff_eq_mul₀ h, hrec]
    rcases k with _ | j
    · simp
    · rw [coeff_X_mul, coeff_laguerre (n + 1) α j]

/-- The explicit representation `L_n^(α) = ∑ k ≤ n, laguerreCoeff n α k X ^ k`, in
characteristic zero. -/
theorem laguerre_eq_sum [CharZero K] (n : ℕ) (α : K) :
    laguerre n α = ∑ k ∈ range (n + 1), C (laguerreCoeff n α k) * X ^ k := by
  ext k
  rw [coeff_laguerre, coeff_sum_range_C_mul_X_pow]

/-- `L_n^(α) (x) = ∑ k ≤ n, laguerreCoeff n α k xᵏ` at every `x`, in characteristic zero. -/
theorem laguerre_eval [CharZero K] (n : ℕ) (α x : K) :
    (laguerre n α).eval x = ∑ k ∈ range (n + 1), laguerreCoeff n α k * x ^ k := by
  rw [laguerre_eq_sum, eval_finsetSum]
  simp

/-- The top coefficient: `laguerreCoeff n α n = (-1)ⁿ / n!`. -/
theorem laguerreCoeff_self (n : ℕ) (α : K) : laguerreCoeff n α n = (-1) ^ n / n ! := by
  simp [laguerreCoeff]

/-- In characteristic zero, `L_n^(α)` has degree `n`, for every `α`. -/
theorem natDegree_laguerre [CharZero K] (n : ℕ) (α : K) : (laguerre n α).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_laguerre, ite_eq_right (by exact_mod_cast hk.not_ge)]
  · rw [coeff_laguerre, ite_eq_left le_rfl, laguerreCoeff_self]
    exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- In characteristic zero, the leading coefficient of `L_n^(α)` is `(-1)ⁿ / n!`. -/
theorem leadingCoeff_laguerre [CharZero K] (n : ℕ) (α : K) :
    (laguerre n α).leadingCoeff = (-1) ^ n / n ! := by
  rw [leadingCoeff, natDegree_laguerre, coeff_laguerre, ite_eq_left le_rfl, laguerreCoeff_self]

/-- `L_n^(α) (0) = (α + 1)_n / n!`, in characteristic zero. -/
theorem laguerre_eval_zero [CharZero K] (n : ℕ) (α : K) :
    (laguerre n α).eval 0 = (ascPochhammer K n).eval (α + 1) / n ! := by
  rw [← coeff_zero_eq_eval_zero, coeff_laguerre, ite_eq_left (Nat.zero_le n)]
  simp [laguerreCoeff]

/-- The plain Laguerre polynomials take the value `L_n (0) = 1`, in characteristic zero. -/
theorem laguerre_zero_eval_zero [CharZero K] (n : ℕ) : (laguerre n (0 : K)).eval 0 = 1 := by
  rw [laguerre_eval_zero, zero_add, ascPochhammer_eval_one, div_self]
  exact Nat.cast_ne_zero.mpr n.factorial_ne_zero

/-- At the cast of a rational `q`, the coefficient `laguerreCoeff n q k` is computed in `ℚ`. -/
theorem laguerreCoeff_ratCast [CharZero K] (n : ℕ) (q : ℚ) (k : ℕ) :
    laguerreCoeff n (q : K) k = ((laguerreCoeff n q k : ℚ) : K) := by
  rw [laguerreCoeff, laguerreCoeff,
    show (q : K) + k + 1 = ((q + k + 1 : ℚ) : K) by push_cast; ring, ascPochhammer_eval_ratCast]
  push_cast
  ring

/-- For a parameter `α` that is the cast of a rational `q`, `L_n^(α) (x)` is the sum of the
monomials with the coefficients `laguerreCoeff n q k` computed in `ℚ`, in every field of
characteristic zero. -/
theorem laguerre_eval_of_ratCast [CharZero K] {α : K} {q : ℚ} (hq : (q : K) = α) (n : ℕ)
    (x : K) :
    (laguerre n α).eval x = ∑ k ∈ range (n + 1), ((laguerreCoeff n q k : ℚ) : K) * x ^ k := by
  rw [laguerre_eval, ← hq]
  simp only [laguerreCoeff_ratCast]

end CAS.Analysis.SpecialFunctions
