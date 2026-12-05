/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.SpecialFunctions.Legendre.Polynomial
public import CAS.Analysis.SpecialFunctions.Pochhammer
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Data.Nat.Factorial.Cast
public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Jacobi polynomials

The Jacobi polynomial `P_n^(α,β)` over a field `K`, for any parameters `α β : K`, is defined by
its explicit representation in powers of `(x - 1) / 2`:

`P_n^(α,β) (x) = ∑ ℓ ≤ n, (α + ℓ + 1)_{n-ℓ} (n + α + β + 1)_ℓ / ((n - ℓ)! ℓ!) ((x - 1) / 2) ^ ℓ`.

In characteristic zero it satisfies the three-term recurrence for all parameters, takes the
value `(α + 1)_n / n!` at `1`, and has degree at most `n` with coefficient
`(n + α + β + 1)_n / (2ⁿ n!)` of `X ^ n`, so degree `n` when that coefficient is not zero. At
`α = β = 0` it is SymLean's Legendre polynomial `legendre n`, whose recurrence
`(n + 2) P_{n+2} = (2n + 3) X P_{n+1} - (n + 1) P_n` follows, and at `α = β = -1/2` it is
`(1/2)_n / n!` times Mathlib's Chebyshev polynomial `Polynomial.Chebyshev.T K n`.

## Main definitions

* `jacobi n α β`: the Jacobi polynomial `P_n^(α,β)` in `K[X]`.
* `jacobiCoeff n α β ℓ`: the coefficient of `((x - 1) / 2) ^ ℓ`.

## Main results

* `jacobi_add_two`: the three-term recurrence.
* `jacobi_eq_sum`, `jacobi_eval`: the explicit representation.
* `jacobi_eval_one`, `natDegree_jacobi_le`, `coeff_jacobi_self`, `natDegree_jacobi`,
  `leadingCoeff_jacobi`: the value at `1`, the degree and the leading coefficient.
* `jacobi_zero_zero`, `legendre_add_two`: `P_n^(0,0) = P_n` and the recurrence of `P_n`.
* `jacobi_neg_half_neg_half`: `P_n^(-1/2,-1/2) = (1/2)_n / n! · T_n`.
* `jacobi_eval_of_ratCast`: the expansion at rational parameters, with coefficients cast from
  `ℚ`, which the commands evaluate in the kernel.

## Implementation notes

We prove the recurrence for the polynomial in the variable `y = (x - 1) / 2`, coefficient by
coefficient, and substitute `y = (X - 1) / 2` afterwards, so that `x = 1 + 2y`. The leading factor
`2 (n + 2) (n + α + β + 2) (2n + α + β + 2)` of the recurrence vanishes for some parameters, which
is why the explicit sum, not the recurrence, defines `jacobi`.

## References

* NIST Digital Library of Mathematical Functions, §18.5 Explicit Representations, Version 1.2.8
  (2026-09-15), <https://dlmf.nist.gov/18.5>. (18.5.7) defines `jacobi`.
* NIST Digital Library of Mathematical Functions, §18.9 Recurrence Relations and Derivatives,
  Version 1.2.8 (2026-09-15), <https://dlmf.nist.gov/18.9>. `jacobi_add_two` is (18.9.1) with the
  coefficients (18.9.2) at `n + 1`, multiplied by `2 (n + 2) (n + α + β + 2) (2n + α + β + 2)`.
* NIST Digital Library of Mathematical Functions, §18.7 Interrelations and Limit Relations,
  Version 1.2.8 (2026-09-15), <https://dlmf.nist.gov/18.7>. (18.7.9) for `P_n = P_n^(0,0)` and
  (18.7.3) for `T_n = P_n^(-1/2,-1/2) / P_n^(-1/2,-1/2) (1)`.
* NIST Digital Library of Mathematical Functions, §18.6 Symmetry, Special Values, and Limits to
  Monomials, Version 1.2.8 (2026-09-15), <https://dlmf.nist.gov/18.6>. Table 18.6.1 for the value
  at `1`.
* NIST Digital Library of Mathematical Functions, §18.3 Definitions, Version 1.2.8 (2026-09-15),
  <https://dlmf.nist.gov/18.3>. Table 18.3.1 for the leading coefficient.
-/

@[expose] public noncomputable section

namespace CAS.Analysis.SpecialFunctions

open _root_.Polynomial Finset Nat

variable {K : Type*} [Field K]

/-- The coefficient `(α + ℓ + 1)_{n-ℓ} (n + α + β + 1)_ℓ / ((n - ℓ)! ℓ!)` of `((x - 1) / 2) ^ ℓ` in
`P_n^(α,β)`, for `ℓ ≤ n`. -/
def jacobiCoeff (n : ℕ) (α β : K) (ℓ : ℕ) : K :=
  (ascPochhammer K (n - ℓ)).eval (α + ℓ + 1) * (ascPochhammer K ℓ).eval (n + α + β + 1) /
    ((n - ℓ)! * ℓ !)

/-- `jacobiCoeff n α β ℓ` with `n - ℓ` written as `r`. -/
theorem jacobiCoeff_of_eq {n ℓ r : ℕ} (h : n = ℓ + r) (α β : K) :
    jacobiCoeff n α β ℓ = (ascPochhammer K r).eval (α + ℓ + 1) *
      (ascPochhammer K ℓ).eval (n + α + β + 1) / (r ! * ℓ !) := by
  rw [jacobiCoeff, show n - ℓ = r by omega]

/-- The coefficients in the variable `y = (x - 1) / 2` satisfy the recurrence of
`jacobi_add_two`, coefficient by coefficient. -/
private theorem jacobiCoeff_rec [CharZero K] (n : ℕ) (α β : K) (ℓ : ℕ) :
    2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2) *
        (if ℓ ≤ n + 2 then jacobiCoeff (n + 2) α β ℓ else 0) =
      (2 * n + α + β + 3) * (((2 * n + α + β + 4) * (2 * n + α + β + 2) + α ^ 2 - β ^ 2) *
          (if ℓ ≤ n + 1 then jacobiCoeff (n + 1) α β ℓ else 0) +
        2 * (2 * n + α + β + 4) * (2 * n + α + β + 2) *
          (match ℓ with | 0 => 0 | j + 1 => if j ≤ n + 1 then jacobiCoeff (n + 1) α β j else 0)) -
      2 * (n + α + 1) * (n + β + 1) * (2 * n + α + β + 4) *
        (if ℓ ≤ n then jacobiCoeff n α β ℓ else 0) := by
  have hf (m : ℕ) : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hs (m : ℕ) : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  rcases ℓ with _ | j
  · simp only [Nat.zero_le, ite_true]
    rw [jacobiCoeff_of_eq (r := n + 2) (by omega), jacobiCoeff_of_eq (r := n + 1) (by omega),
      jacobiCoeff_of_eq (r := n) (by omega)]
    simp only [ascPochhammer_zero, eval_one, ascPochhammer_succ_eval, Nat.factorial_succ,
      Nat.factorial_zero]
    have := hs n
    have := hs (n + 1)
    push_cast at *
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
      rw [jacobiCoeff_of_eq (r := m + 2) (by omega), jacobiCoeff_of_eq (r := m + 1) (by omega),
        jacobiCoeff_of_eq (r := m + 2) (by omega), jacobiCoeff_of_eq (r := m) (by omega)]
      set a : K := α + ((j + 1 : ℕ) : K) + 1 with ha
      set b : K := ((j + 1 + m + 1 : ℕ) : K) + α + β + 1 with hb
      have hP3 : (ascPochhammer K (m + 2)).eval (α + (j : K) + 1) =
          (α + j + 1) * ((ascPochhammer K m).eval a * (a + m)) := by
        rw [ascPochhammer_succ_eval, ← ascPochhammer_eval_succ,
          show α + (j : K) + 1 + 1 = a by rw [ha]; push_cast; ring, ascPochhammer_succ_eval]
      have hd : (ascPochhammer K (j + 1)).eval (((j + 1 + m : ℕ) : K) + α + β + 1) =
          (((j + 1 + m : ℕ) : K) + α + β + 1) * (ascPochhammer K j).eval b := by
        rw [ascPochhammer_succ_eval, ← ascPochhammer_eval_succ,
          show ((j + 1 + m : ℕ) : K) + α + β + 1 + 1 = b by rw [hb]; push_cast; ring]
      have hE : b * (ascPochhammer K (j + 1)).eval (((j + 1 + m + 2 : ℕ) : K) + α + β + 1) =
          (ascPochhammer K j).eval b * (b + j) * (b + (j + 1 : ℕ)) := by
        rw [show ((j + 1 + m + 2 : ℕ) : K) + α + β + 1 = b + 1 by rw [hb]; push_cast; ring,
          ascPochhammer_eval_succ, ascPochhammer_succ_eval]
      rw [hP3, hd]
      generalize (ascPochhammer K (j + 1)).eval (((j + 1 + m + 2 : ℕ) : K) + α + β + 1) = E at hE ⊢
      simp only [ascPochhammer_succ_eval]
      generalize (ascPochhammer K m).eval a = A at *
      generalize (ascPochhammer K j).eval b = D at *
      linear_combination (norm := skip)
        (2 * (((j + 1 + m : ℕ) : K) + 2) * (2 * ((j + 1 + m : ℕ) : K) + α + β + 2) *
          (A * (a + m) * (a + (m + 1 : ℕ))) / (((m + 2)! : ℕ) * ((j + 1)! : ℕ))) * hE
      rw [ha, hb]
      have := hs m
      have := hs (m + 1)
      have := hs j
      simp only [Nat.factorial_succ]
      push_cast at *
      field_simp
      ring
    · simp only [show j + 1 ≤ j + 2 by omega, show j + 1 ≤ j + 1 by omega,
        show j ≤ j + 1 by omega, show ¬ j + 1 ≤ j by omega, ite_true, ite_false]
      rw [jacobiCoeff_of_eq (r := 1) (by omega), jacobiCoeff_of_eq (r := 0) (by omega),
        jacobiCoeff_of_eq (r := 1) (by omega)]
      set b : K := ((j + 1 : ℕ) : K) + α + β + 1 with hb
      have hE : b * (ascPochhammer K (j + 1)).eval (((j + 2 : ℕ) : K) + α + β + 1) =
          (ascPochhammer K j).eval b * (b + j) * (b + (j + 1 : ℕ)) := by
        rw [show ((j + 2 : ℕ) : K) + α + β + 1 = b + 1 by rw [hb]; push_cast; ring,
          ascPochhammer_eval_succ, ascPochhammer_succ_eval]
      generalize (ascPochhammer K (j + 1)).eval (((j + 2 : ℕ) : K) + α + β + 1) = E at hE ⊢
      simp only [ascPochhammer_succ_eval, ascPochhammer_zero, eval_one, one_mul]
      generalize (ascPochhammer K j).eval b = D at *
      linear_combination (norm := skip)
        (2 * ((j : K) + 2) * (2 * (j : K) + α + β + 2) * (α + ((j + 1 : ℕ) : K) + 1) /
          (((1)! : ℕ) * ((j + 1)! : ℕ))) * hE
      rw [hb]
      have := hs j
      simp only [Nat.factorial_succ]
      push_cast at *
      field_simp
      ring
    · simp only [show n + 1 + 1 ≤ n + 2 by omega, show ¬ n + 1 + 1 ≤ n + 1 by omega,
        show n + 1 ≤ n + 1 by omega, show ¬ n + 1 + 1 ≤ n by omega, ite_true, ite_false]
      rw [jacobiCoeff_of_eq (r := 0) (by omega), jacobiCoeff_of_eq (r := 0) (by omega)]
      set b : K := ((n + 1 : ℕ) : K) + α + β + 1 with hb
      have hE : b * (ascPochhammer K (n + 1 + 1)).eval (((n + 2 : ℕ) : K) + α + β + 1) =
          (ascPochhammer K (n + 1)).eval b * (b + (n + 1 : ℕ)) * (b + (n + 1 + 1 : ℕ)) := by
        rw [show ((n + 2 : ℕ) : K) + α + β + 1 = b + 1 by rw [hb]; push_cast; ring,
          ascPochhammer_eval_succ, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      generalize (ascPochhammer K (n + 1 + 1)).eval (((n + 2 : ℕ) : K) + α + β + 1) = E at hE ⊢
      simp only [ascPochhammer_zero, eval_one, one_mul]
      generalize (ascPochhammer K (n + 1)).eval b = D at *
      linear_combination (norm := skip)
        (2 * ((n : K) + 2) * (2 * (n : K) + α + β + 2) / (((0)! : ℕ) * ((n + 1 + 1)! : ℕ))) * hE
      rw [hb]
      have := hs n
      have := hs (n + 1)
      simp only [Nat.factorial_succ]
      push_cast at *
      field_simp
      ring

/-- The Jacobi polynomial `P_n^(α,β) (x) = ∑ ℓ ≤ n, jacobiCoeff n α β ℓ ((x - 1) / 2) ^ ℓ`, for all
parameters `α` and `β`. -/
def jacobi (n : ℕ) (α β : K) : K[X] :=
  (∑ ℓ ∈ range (n + 1), C (jacobiCoeff n α β ℓ) * X ^ ℓ).comp (C 2⁻¹ * (X - 1))

/-- `P_n^(α,β) = ∑ ℓ ≤ n, jacobiCoeff n α β ℓ ((X - 1) / 2) ^ ℓ` as a polynomial. -/
theorem jacobi_eq_sum (n : ℕ) (α β : K) :
    jacobi n α β = ∑ ℓ ∈ range (n + 1), C (jacobiCoeff n α β ℓ) * (C 2⁻¹ * (X - 1)) ^ ℓ := by
  simp [jacobi, mul_comp]

/-- `P_n^(α,β) (x) = ∑ ℓ ≤ n, jacobiCoeff n α β ℓ ((x - 1) / 2) ^ ℓ` at every `x`. -/
theorem jacobi_eval (n : ℕ) (α β x : K) :
    (jacobi n α β).eval x = ∑ ℓ ∈ range (n + 1), jacobiCoeff n α β ℓ * ((x - 1) / 2) ^ ℓ := by
  rw [jacobi_eq_sum, eval_finsetSum]
  simp [div_eq_inv_mul]

/-- `P_0^(α,β) = 1`. -/
theorem jacobi_zero (α β : K) : jacobi 0 α β = 1 := by
  simp [jacobi_eq_sum, jacobiCoeff]

/-- `P_1^(α,β) = ((α + β + 2) X + α - β) / 2`, in characteristic zero. -/
theorem jacobi_one [CharZero K] (α β : K) :
    jacobi 1 α β = C ((α + β + 2) / 2) * X + C ((α - β) / 2) := by
  refine Polynomial.funext fun x ↦ ?_
  simp only [jacobi_eval, sum_range_succ, sum_range_zero, jacobiCoeff, Nat.sub_zero, Nat.sub_self,
    ascPochhammer_one, ascPochhammer_zero, eval_X, eval_one, eval_add, eval_mul, eval_C]
  norm_num
  ring

/-- The three-term recurrence
`2 (n + 2) (n + α + β + 2) (2n + α + β + 2) P_{n+2} =
(2n + α + β + 3) ((2n + α + β + 4) (2n + α + β + 2) X + α² - β²) P_{n+1} -
2 (n + α + 1) (n + β + 1) (2n + α + β + 4) P_n`, for all parameters, in every field of
characteristic zero. -/
theorem jacobi_add_two [CharZero K] (n : ℕ) (α β : K) :
    C (2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2)) * jacobi (n + 2) α β =
      (C ((2 * n + α + β + 3) * (2 * n + α + β + 4) * (2 * n + α + β + 2)) * X +
          C ((2 * n + α + β + 3) * (α ^ 2 - β ^ 2))) * jacobi (n + 1) α β -
        C (2 * (n + α + 1) * (n + β + 1) * (2 * n + α + β + 4)) * jacobi n α β := by
  set Q : ℕ → K[X] := fun m ↦ ∑ ℓ ∈ range (m + 1), C (jacobiCoeff m α β ℓ) * X ^ ℓ with hQ
  have hY : (1 + 2 * X : K[X]).comp (C 2⁻¹ * (X - 1)) = X := by
    rw [show (1 + 2 * X : K[X]) = 1 + C 2 * X by rw [C_ofNat]]
    simp only [add_comp, one_comp, mul_comp, X_comp, C_comp]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ two_ne_zero, C_1]
    ring
  have hQrec : C (2 * (n + 2) * (n + α + β + 2) * (2 * n + α + β + 2)) * Q (n + 2) =
      (C ((2 * n + α + β + 3) * (2 * n + α + β + 4) * (2 * n + α + β + 2)) * (1 + 2 * X) +
          C ((2 * n + α + β + 3) * (α ^ 2 - β ^ 2))) * Q (n + 1) -
        C (2 * (n + α + 1) * (n + β + 1) * (2 * n + α + β + 4)) * Q n := by
    ext ℓ
    have h := jacobiCoeff_rec n α β ℓ
    have hsplit : ∀ (a b : K) (p : K[X]), (C a * (1 + 2 * X) + C b) * p =
        C (a + b) * p + C (2 * a) * (X * p) := fun a b p ↦ by
      simp only [map_add, map_mul, C_ofNat]; ring
    rw [hsplit, coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul]
    simp only [hQ, coeff_sum_range_C_mul_X_pow]
    rw [h]
    rcases ℓ with _ | j
    · simp only [coeff_X_mul_zero]
      ring
    · rw [coeff_X_mul, coeff_sum_range_C_mul_X_pow]
      ring
  have := congrArg (·.comp (C 2⁻¹ * (X - 1))) hQrec
  simp only [mul_comp, sub_comp, add_comp, C_comp, hY] at this
  exact this

/-- `P_n^(α,β) (1) = (α + 1)_n / n!`, in characteristic zero. -/
theorem jacobi_eval_one [CharZero K] (n : ℕ) (α β : K) :
    (jacobi n α β).eval 1 = (ascPochhammer K n).eval (α + 1) / n ! := by
  rw [jacobi_eval, sum_range_succ', sub_self, zero_div]
  simp [jacobiCoeff]

/-- The Jacobi polynomials with `α = β = 0` are the Legendre polynomials: `P_n^(0,0) = P_n`. -/
theorem jacobi_zero_zero (n : ℕ) : jacobi n (0 : ℝ) 0 = legendre n := by
  have hY : C (1 / 2 : ℝ) * (1 - X) = (C (-1 : ℝ) * X).comp (C (2⁻¹ : ℝ) * (X - 1)) := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul]
    rw [show (-1 : ℝ) * 2⁻¹ = -(1 / 2) by norm_num, C_neg]
    ring
  rw [legendre, hY, ← comp_assoc, jacobi]
  refine congrArg (fun p : ℝ[X] ↦ p.comp _) ?_
  ext k
  rw [coeff_sum_range_C_mul_X_pow, comp_C_mul_X_coeff, coeff_map, coeff_shiftedLegendre]
  split_ifs with hk
  · obtain ⟨r, rfl⟩ : ∃ r, n = k + r := ⟨n - k, by omega⟩
    rw [jacobiCoeff_of_eq rfl]
    have h1 := factorial_mul_ascPochhammer ℝ k r
    have h2 := factorial_mul_ascPochhammer ℝ (k + r) k
    have hc1 : ((k + r).choose k : ℝ) * k ! * r ! = (k + r)! := by
      have := Nat.choose_mul_factorial_mul_factorial (n := k + r) (k := k) (by omega)
      rw [show k + r - k = r by omega] at this
      exact_mod_cast this
    have hc2 : ((k + r + k).choose (k + r) : ℝ) * (k + r)! * k ! = (k + r + k)! := by
      have := Nat.choose_mul_factorial_mul_factorial (n := k + r + k) (k := k + r) (by omega)
      rw [show k + r + k - (k + r) = k by omega] at this
      exact_mod_cast this
    have hf (m : ℕ) : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    simp only [zero_add, add_zero, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_natCast]
    generalize eval ((k : ℝ) + 1) (ascPochhammer ℝ r) = P₁ at *
    generalize eval (((k + r : ℕ) : ℝ) + 1) (ascPochhammer ℝ k) = P₂ at *
    have e : ((-1 : ℝ) ^ k) * ((-1) ^ k) = 1 := by rw [← mul_pow]; norm_num
    rw [div_eq_iff (mul_ne_zero (hf r) (hf k))]
    apply mul_left_cancel₀ (mul_ne_zero (hf k) (hf (k + r)))
    linear_combination (((k + r)! : ℝ) * P₂) * h1 + ((k + r)! : ℝ) * h2 -
      (((k + r + k).choose (k + r) : ℝ) * (k + r)! * k !) * hc1 - ((k + r)! : ℝ) * hc2 -
      ((k ! : ℝ) * (k + r)! * (k + r).choose k * (k + r + k).choose (k + r) * r ! * k !) * e
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- Bonnet's recurrence `(n + 2) P_{n+2} = (2n + 3) X P_{n+1} - (n + 1) P_n` of the Legendre
polynomials, from `jacobi_add_two` at `α = β = 0`. -/
theorem legendre_add_two (n : ℕ) :
    C ((n : ℝ) + 2) * legendre (n + 2) =
      C (2 * (n : ℝ) + 3) * X * legendre (n + 1) - C ((n : ℝ) + 1) * legendre n := by
  have h := jacobi_add_two n (0 : ℝ) 0
  simp only [jacobi_zero_zero, add_zero, zero_pow two_ne_zero, sub_self, mul_zero, map_zero,
    add_zero] at h
  have hn : C (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) ≠ 0 :=
    C_ne_zero.mpr (by positivity)
  apply mul_left_cancel₀ hn
  have e1 : C (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) * C ((n : ℝ) + 2) =
      C (2 * ((n : ℝ) + 2) * ((n : ℝ) + 2) * (2 * n + 2)) := by rw [← C_mul]; congr 1; ring
  have e2 : C (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) * C (2 * (n : ℝ) + 3) =
      C ((2 * (n : ℝ) + 3) * (2 * n + 4) * (2 * n + 2)) := by rw [← C_mul]; congr 1; ring
  have e3 : C (4 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) * C ((n : ℝ) + 1) =
      C (2 * ((n : ℝ) + 1) * (n + 1) * (2 * n + 4)) := by rw [← C_mul]; congr 1; ring
  linear_combination (legendre (n + 2)) * e1 - (X * legendre (n + 1)) * e2 +
    legendre n * e3 + h

/-- The Jacobi polynomials with `α = β = -1/2` are the Chebyshev polynomials of the first kind,
normalized by `P_n^(-1/2,-1/2) (1) = (1/2)_n / n!`:
`P_n^(-1/2,-1/2) = (1/2)_n / n! · T_n`, in every field of characteristic zero. -/
theorem jacobi_neg_half_neg_half [CharZero K] :
    ∀ n : ℕ, jacobi n (-1 / 2 : K) (-1 / 2) =
      C ((ascPochhammer K n).eval (1 / 2) / n !) * Chebyshev.T K n
  | 0 => by simp [jacobi_zero]
  | 1 => by
    rw [jacobi_one]
    simp only [Nat.cast_one, Chebyshev.T_one, ascPochhammer_one, eval_X, Nat.factorial_one]
    norm_num
  | n + 2 => by
    have h := jacobi_add_two n (-1 / 2 : K) (-1 / 2)
    rw [jacobi_neg_half_neg_half (n + 1), jacobi_neg_half_neg_half n] at h
    have hL : C (2 * ((n : K) + 2) * ((n : K) + 1) * (2 * n + 1)) ≠ 0 := by
      refine C_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_)
      · exact_mod_cast (Nat.cast_add_one_ne_zero (R := K) (n + 1))
      · exact Nat.cast_add_one_ne_zero n
      · exact_mod_cast (Nat.cast_add_one_ne_zero (R := K) (2 * n))
    apply mul_left_cancel₀ hL
    have hT : Chebyshev.T K ((n + 2 : ℕ) : ℤ) =
        2 * X * Chebyshev.T K ((n + 1 : ℕ) : ℤ) - Chebyshev.T K (n : ℤ) := by
      push_cast
      exact Chebyshev.T_add_two K n
    rw [hT]
    have hs (m : ℕ) : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
    have hf (m : ℕ) : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have h2n : (2 * n : K) + 1 ≠ 0 := by exact_mod_cast Nat.cast_add_one_ne_zero (R := K) (2 * n)
    have hn2 : (n : K) + 2 ≠ 0 := by exact_mod_cast Nat.cast_add_one_ne_zero (R := K) (n + 1)
    have hn2' : (n : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.cast_add_one_ne_zero (R := K) (n + 1)
    set p := (ascPochhammer K n).eval (1 / 2 : K) with hp
    have f1 : C (2 * ((n : K) + 2) * ((n : K) + 1) * (2 * n + 1)) =
        C (2 * ((n : K) + 2) * ((n : K) + -1 / 2 + -1 / 2 + 2) *
          (2 * n + -1 / 2 + -1 / 2 + 2)) := by
      congr 1; ring
    have f2 : C (2 * ((n : K) + 2) * ((n : K) + 1) * (2 * n + 1)) *
          C ((ascPochhammer K (n + 2)).eval (1 / 2) / ((n + 2 : ℕ) ! : K)) * 2 =
        C ((2 * (n : K) + -1 / 2 + -1 / 2 + 3) * (2 * n + -1 / 2 + -1 / 2 + 4) *
            (2 * n + -1 / 2 + -1 / 2 + 2)) *
          C ((ascPochhammer K (n + 1)).eval (1 / 2) / ((n + 1 : ℕ) ! : K)) := by
      rw [← C_mul, ← C_ofNat, ← C_mul, ← C_mul]
      congr 1
      simp only [ascPochhammer_succ_eval, Nat.factorial_succ, ← hp]
      push_cast
      field_simp
      ring
    have f3 : C (2 * ((n : K) + 2) * ((n : K) + 1) * (2 * n + 1)) *
          C ((ascPochhammer K (n + 2)).eval (1 / 2) / ((n + 2 : ℕ) ! : K)) =
        C (2 * ((n : K) + -1 / 2 + 1) * ((n : K) + -1 / 2 + 1) * (2 * n + -1 / 2 + -1 / 2 + 4)) *
          C (p / (n ! : K)) := by
      rw [← C_mul, ← C_mul]
      congr 1
      simp only [ascPochhammer_succ_eval, Nat.factorial_succ, ← hp]
      push_cast
      field_simp
      ring
    have f4 : C ((2 * (n : K) + -1 / 2 + -1 / 2 + 3) * ((-1 / 2 : K) ^ 2 - (-1 / 2) ^ 2)) = 0 := by
      rw [sub_self, mul_zero, C_0]
    linear_combination jacobi (n + 2) (-1 / 2 : K) (-1 / 2) * f1 + h -
      (X * Chebyshev.T K ((n + 1 : ℕ) : ℤ)) * f2 + Chebyshev.T K (n : ℤ) * f3 +
      (C ((ascPochhammer K (n + 1)).eval (1 / 2) / ((n + 1 : ℕ) ! : K)) *
        Chebyshev.T K ((n + 1 : ℕ) : ℤ)) * f4

/-- `P_n^(α,β)` has degree at most `n`. -/
theorem natDegree_jacobi_le (n : ℕ) (α β : K) : (jacobi n α β).natDegree ≤ n := by
  rw [jacobi]
  refine natDegree_comp_le.trans ?_
  have h1 : (∑ ℓ ∈ range (n + 1), C (jacobiCoeff n α β ℓ) * X ^ ℓ).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_sum_range_C_mul_X_pow, ite_eq_right fun h ↦ absurd h (by exact_mod_cast hk.not_ge)]
  have h2 : (C 2⁻¹ * (X - 1) : K[X]).natDegree ≤ 1 := by compute_degree
  calc _ ≤ n * 1 := Nat.mul_le_mul h1 h2
    _ = n := mul_one n

/-- The coefficient of `X ^ n` in `P_n^(α,β)` is `(n + α + β + 1)_n / (2ⁿ n!)`. -/
theorem coeff_jacobi_self (n : ℕ) (α β : K) :
    (jacobi n α β).coeff n = (ascPochhammer K n).eval (n + α + β + 1) / (2 ^ n * n !) := by
  have hY : (C 2⁻¹ * (X - 1) : K[X]).natDegree ≤ 1 := by compute_degree
  rw [jacobi_eq_sum, finsetSum_coeff, sum_range_succ, sum_eq_zero, zero_add, coeff_C_mul]
  · have h := coeff_pow_of_natDegree_le (m := n) hY
    rw [mul_one] at h
    rw [h]
    simp [jacobiCoeff, coeff_X, coeff_one]
    ring
  · intro ℓ hℓ
    rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
    calc _ ≤ ℓ * 1 := natDegree_pow_le_of_le ℓ hY
      _ < n := by simpa using hℓ

/-- `P_n^(α,β)` has degree `n` when `(n + α + β + 1)_n ≠ 0`, in characteristic zero. -/
theorem natDegree_jacobi [CharZero K] {n : ℕ} {α β : K}
    (h : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0) : (jacobi n α β).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_jacobi_le n α β) ?_
  rw [coeff_jacobi_self]
  exact div_ne_zero h (mul_ne_zero (pow_ne_zero _ two_ne_zero)
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero))

/-- The leading coefficient `(n + α + β + 1)_n / (2ⁿ n!)` of `P_n^(α,β)`, when
`(n + α + β + 1)_n ≠ 0`, in characteristic zero. -/
theorem leadingCoeff_jacobi [CharZero K] {n : ℕ} {α β : K}
    (h : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0) :
    (jacobi n α β).leadingCoeff = (ascPochhammer K n).eval (n + α + β + 1) / (2 ^ n * n !) := by
  rw [leadingCoeff, natDegree_jacobi h, coeff_jacobi_self]

/-- At the casts of rationals `a` and `b`, the coefficient `jacobiCoeff n a b ℓ` is computed in
`ℚ`. -/
theorem jacobiCoeff_ratCast [CharZero K] (n : ℕ) (a b : ℚ) (ℓ : ℕ) :
    jacobiCoeff n (a : K) (b : K) ℓ = ((jacobiCoeff n a b ℓ : ℚ) : K) := by
  rw [jacobiCoeff, jacobiCoeff,
    show (a : K) + ℓ + 1 = ((a + ℓ + 1 : ℚ) : K) by push_cast; ring,
    show (n : K) + a + b + 1 = ((n + a + b + 1 : ℚ) : K) by push_cast; ring,
    ascPochhammer_eval_ratCast, ascPochhammer_eval_ratCast]
  push_cast
  ring

/-- For parameters `α` and `β` that are the casts of rationals `a` and `b`, `P_n^(α,β) (x)` is the
sum of the powers of `(x - 1) / 2` with the coefficients `jacobiCoeff n a b ℓ` computed in `ℚ`,
in every field of characteristic zero. -/
theorem jacobi_eval_of_ratCast [CharZero K] {α β : K} {a b : ℚ} (ha : (a : K) = α)
    (hb : (b : K) = β) (n : ℕ) (x : K) :
    (jacobi n α β).eval x =
      ∑ ℓ ∈ range (n + 1), ((jacobiCoeff n a b ℓ : ℚ) : K) * ((x - 1) / 2) ^ ℓ := by
  rw [jacobi_eval, ← ha, ← hb]
  simp only [jacobiCoeff_ratCast]

end CAS.Analysis.SpecialFunctions
