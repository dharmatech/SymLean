/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Analysis.SpecialFunctions.Jacobi
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Gegenbauer polynomials

The Gegenbauer, or ultraspherical, polynomial `C_n^(α)` over a field `K`, for any parameter
`α : K` (DLMF's `λ`), is defined by the three-term recurrence `C₀ = 1`, `C₁ = 2α X` and
`(n + 2) C_{n+2} = 2 (n + 1 + α) X C_{n+1} - (n + 2α) C_n`. In characteristic zero the coefficient
of `X ^ (n - 2k)` is `(-1)ᵏ (α)_{n-k} 2^(n-2k) / (k! (n - 2k)!)` and the other coefficients
vanish, so `C_n^(α)` has degree at most `n`, with coefficient `2ⁿ (α)_n / n!` of `X ^ n`. At
`α = 1/2` it is SymLean's Legendre polynomial `legendre n`, and at `α = 1` Mathlib's Chebyshev
polynomial of the second kind `Polynomial.Chebyshev.U K n`. At `α = 0` the recurrence gives
`C_n^(0) = 0` for `n ≥ 1`.

## Main definitions

* `gegenbauer n α`: the Gegenbauer polynomial `C_n^(α)` in `K[X]`.
* `gegenbauerCoeff n α j`: the coefficient of `X ^ j`.

## Main results

* `gegenbauer_add_two`: the three-term recurrence, in every field of characteristic zero.
* `coeff_gegenbauer`, `gegenbauer_eval`: the explicit representation.
* `natDegree_gegenbauer_le`, `coeff_gegenbauer_self`, `natDegree_gegenbauer`,
  `leadingCoeff_gegenbauer`: the degree and the leading coefficient.
* `gegenbauer_half_eq_legendre`, `gegenbauer_one_eq_U`: `C_n^(1/2) = P_n` and `C_n^(1) = U_n`.
* `gegenbauer_eval_of_ratCast`: the expansion at a rational parameter, with coefficients cast
  from `ℚ`, which the commands evaluate in the kernel.

## References

* NIST Digital Library of Mathematical Functions, §18.9 Recurrence Relations and Derivatives,
  Version 1.2.8 (2026-09-15), <https://dlmf.nist.gov/18.9>. The recurrence (18.9.1) with the
  ultraspherical entries of Table 18.9.1 defines `gegenbauer`.
* NIST Digital Library of Mathematical Functions, §18.5 Explicit Representations, Version 1.2.8
  (2026-09-15), <https://dlmf.nist.gov/18.5>. (18.5.10) is `coeff_gegenbauer`.
* NIST Digital Library of Mathematical Functions, §18.7 Interrelations and Limit Relations,
  Version 1.2.8 (2026-09-15), <https://dlmf.nist.gov/18.7>. (18.7.9) for `P_n = C_n^(1/2)` and
  (18.7.4) for `U_n = C_n^(1)`.
* NIST Digital Library of Mathematical Functions, §18.3 Definitions, Version 1.2.8 (2026-09-15),
  <https://dlmf.nist.gov/18.3>. Table 18.3.1 for the leading coefficient.
-/

@[expose] public noncomputable section

namespace CAS.Analysis.SpecialFunctions

open _root_.Polynomial Finset Nat

variable {K : Type*} [Field K]

/-- The Gegenbauer (ultraspherical) polynomial `C_n^(α)`, written `C_n^(λ)` in DLMF: `C₀ = 1`,
`C₁ = 2α X` and `C_{n+2} = (2 (n + 1 + α) X C_{n+1} - (n + 2α) C_n) / (n + 2)`. -/
def gegenbauer : ℕ → K → K[X]
  | 0, _ => 1
  | 1, α => C (2 * α) * X
  | n + 2, α => C ((n + 2 : K)⁻¹) *
      (C (2 * (n + 1 + α)) * X * gegenbauer (n + 1) α - C (n + 2 * α) * gegenbauer n α)

/-- The coefficient of `X ^ j` in `C_n^(α)`: `(-1)ᵏ (α)_{n-k} 2ʲ / (k! j!)` when `n = j + 2k`, and
`0` otherwise. -/
def gegenbauerCoeff (n : ℕ) (α : K) (j : ℕ) : K :=
  if j ≤ n ∧ (n - j) % 2 = 0 then
    (-1) ^ ((n - j) / 2) * (ascPochhammer K ((n + j) / 2)).eval α * 2 ^ j /
      (((n - j) / 2)! * j !)
  else 0

/-- `gegenbauerCoeff n α j` when `n = j + 2k`. -/
theorem gegenbauerCoeff_of_eq {n j k : ℕ} (h : n = j + 2 * k) (α : K) :
    gegenbauerCoeff n α j = (-1) ^ k * (ascPochhammer K (j + k)).eval α * 2 ^ j / (k ! * j !) := by
  rw [gegenbauerCoeff, ite_eq_left (by omega), show (n - j) / 2 = k by omega,
    show (n + j) / 2 = j + k by omega]

/-- `gegenbauerCoeff n α j = 0` unless `n = j + 2k` for some `k`. -/
theorem gegenbauerCoeff_of_not {n j : ℕ} (h : ¬ ∃ k, n = j + 2 * k) (α : K) :
    gegenbauerCoeff n α j = 0 := by
  rw [gegenbauerCoeff, ite_eq_right]
  rintro ⟨h1, h2⟩
  exact h ⟨(n - j) / 2, by omega⟩

/-- The three-term recurrence `(n + 2) C_{n+2} = 2 (n + 1 + α) X C_{n+1} - (n + 2α) C_n`, in every
field of characteristic zero. -/
theorem gegenbauer_add_two [CharZero K] (n : ℕ) (α : K) :
    C ((n : K) + 2) * gegenbauer (n + 2) α =
      C (2 * (n + 1 + α)) * X * gegenbauer (n + 1) α - C (n + 2 * α) * gegenbauer n α := by
  have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast at h
  rw [gegenbauer, ← mul_assoc, ← C_mul, mul_inv_cancel₀ h, C_1, one_mul]

/-- The coefficients satisfy the recurrence of `gegenbauer_add_two`, coefficient by
coefficient. -/
private theorem gegenbauerCoeff_rec [CharZero K] (n : ℕ) (α : K) (j : ℕ) :
    ((n : K) + 2) * gegenbauerCoeff (n + 2) α j =
      2 * (n + 1 + α) * (match j with | 0 => 0 | i + 1 => gegenbauerCoeff (n + 1) α i) -
        (n + 2 * α) * gegenbauerCoeff n α j := by
  have hf (m : ℕ) : (m ! : K) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hs (m : ℕ) : (m : K) + 1 ≠ 0 := Nat.cast_add_one_ne_zero m
  rcases j with _ | i
  · rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [gegenbauerCoeff_of_eq (n := k + k + 2) (j := 0) (k := k + 1) (by omega),
        gegenbauerCoeff_of_eq (n := k + k) (j := 0) (k := k) (by omega)]
      simp only [zero_add, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
        ascPochhammer_succ_eval, Nat.factorial_succ]
      have := hs k
      push_cast at *
      field_simp
      ring
    · rw [gegenbauerCoeff_of_not (n := 2 * k + 1 + 2) (j := 0) (by omega),
        gegenbauerCoeff_of_not (n := 2 * k + 1) (j := 0) (by omega)]
      simp
  · dsimp only
    rcases lt_or_ge (n + 2) (i + 1) with h | h
    · rw [gegenbauerCoeff_of_not (n := n + 2) (j := i + 1) (by omega),
        gegenbauerCoeff_of_not (n := n + 1) (j := i) (by omega),
        gegenbauerCoeff_of_not (n := n) (j := i + 1) (by omega)]
      simp
    obtain ⟨k, hk⟩ | ⟨k, hk⟩ := Nat.even_or_odd (n + 2 - (i + 1))
    · rcases k with _ | k
      · obtain rfl : i = n + 1 := by omega
        rw [gegenbauerCoeff_of_eq (n := n + 2) (j := n + 1 + 1) (k := 0) (by omega),
          gegenbauerCoeff_of_eq (n := n + 1) (j := n + 1) (k := 0) (by omega),
          gegenbauerCoeff_of_not (n := n) (j := n + 1 + 1) (by omega)]
        simp only [add_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one,
          ascPochhammer_succ_eval, Nat.factorial_succ, pow_succ]
        have := hs n
        have := hs (n + 1)
        push_cast at *
        field_simp
        ring
      · obtain rfl : n = i + 1 + 2 * k := by omega
        rw [gegenbauerCoeff_of_eq (n := i + 1 + 2 * k + 2) (j := i + 1) (k := k + 1) (by omega),
          gegenbauerCoeff_of_eq (n := i + 1 + 2 * k + 1) (j := i) (k := k + 1) (by omega),
          gegenbauerCoeff_of_eq (n := i + 1 + 2 * k) (j := i + 1) (k := k) rfl]
        rw [show i + (k + 1) = i + 1 + k by omega, show i + 1 + (k + 1) = (i + 1 + k) + 1 by omega,
          ascPochhammer_succ_eval]
        simp only [Nat.factorial_succ, pow_succ]
        have := hs k
        have := hs i
        push_cast at *
        field_simp
        ring
    · rw [gegenbauerCoeff_of_not (n := n + 2) (j := i + 1) (by omega),
        gegenbauerCoeff_of_not (n := n + 1) (j := i) (by omega),
        gegenbauerCoeff_of_not (n := n) (j := i + 1) (by omega)]
      simp

/-- In characteristic zero, the coefficient of `X ^ j` in `C_n^(α)` is `gegenbauerCoeff n α j`,
for every `j`. -/
theorem coeff_gegenbauer [CharZero K] : ∀ (n : ℕ) (α : K) (j : ℕ),
    (gegenbauer n α).coeff j = gegenbauerCoeff n α j
  | 0, α, j => by
    rcases j with _ | j
    · simp [gegenbauer, gegenbauerCoeff]
    · rw [gegenbauerCoeff_of_not (by omega)]
      simp [gegenbauer, coeff_one]
  | 1, α, j => by
    rcases j with _ | _ | j
    · rw [gegenbauerCoeff_of_not (by omega)]
      simp [gegenbauer]
    · rw [gegenbauerCoeff_of_eq (k := 0) (by omega)]
      simp [gegenbauer]
      ring
    · rw [gegenbauerCoeff_of_not (by omega)]
      simp [gegenbauer]
  | n + 2, α, j => by
    have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h
    rw [gegenbauer, coeff_C_mul, coeff_sub, coeff_C_mul, mul_assoc, coeff_C_mul,
      coeff_gegenbauer n α j, inv_mul_eq_iff_eq_mul₀ h, gegenbauerCoeff_rec]
    rcases j with _ | i
    · simp
    · rw [coeff_X_mul, coeff_gegenbauer (n + 1) α i]

/-- `C_n^(α) (x) = ∑ j ≤ n, gegenbauerCoeff n α j xʲ` at every `x`, in characteristic zero. -/
theorem gegenbauer_eval [CharZero K] (n : ℕ) (α x : K) :
    (gegenbauer n α).eval x = ∑ j ∈ range (n + 1), gegenbauerCoeff n α j * x ^ j := by
  have hdeg : (gegenbauer n α).natDegree < n + 1 := by
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_)
    rw [coeff_gegenbauer, gegenbauerCoeff_of_not]
    rintro ⟨k, hk⟩
    omega
  rw [eval_eq_sum_range' hdeg]
  simp [coeff_gegenbauer, mul_comm]

/-- The coefficient of `X ^ n` in `C_n^(α)` is `2ⁿ (α)_n / n!`, in characteristic zero. -/
theorem coeff_gegenbauer_self [CharZero K] (n : ℕ) (α : K) :
    (gegenbauer n α).coeff n = 2 ^ n * (ascPochhammer K n).eval α / n ! := by
  rw [coeff_gegenbauer, gegenbauerCoeff_of_eq (k := 0) (by omega)]
  simp
  ring

/-- `C_n^(α)` has degree at most `n`, in characteristic zero. -/
theorem natDegree_gegenbauer_le [CharZero K] (n : ℕ) (α : K) :
    (gegenbauer n α).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
    rw [coeff_gegenbauer, gegenbauerCoeff_of_not]
    rintro ⟨k, hk⟩
    omega

/-- `C_n^(α)` has degree `n` when `(α)_n ≠ 0`, in characteristic zero. -/
theorem natDegree_gegenbauer [CharZero K] {n : ℕ} {α : K}
    (h : (ascPochhammer K n).eval α ≠ 0) : (gegenbauer n α).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_gegenbauer_le n α) ?_
  rw [coeff_gegenbauer_self]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) h)
    (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- The leading coefficient `2ⁿ (α)_n / n!` of `C_n^(α)`, when `(α)_n ≠ 0`, in characteristic
zero. -/
theorem leadingCoeff_gegenbauer [CharZero K] {n : ℕ} {α : K}
    (h : (ascPochhammer K n).eval α ≠ 0) :
    (gegenbauer n α).leadingCoeff = 2 ^ n * (ascPochhammer K n).eval α / n ! := by
  rw [leadingCoeff, natDegree_gegenbauer h, coeff_gegenbauer_self]

/-- The Gegenbauer polynomials with `α = 1` are the Chebyshev polynomials of the second kind:
`C_n^(1) = U_n`, in every field of characteristic zero. -/
theorem gegenbauer_one_eq_U [CharZero K] : ∀ n : ℕ, gegenbauer n (1 : K) = Chebyshev.U K n
  | 0 => by simp [gegenbauer]
  | 1 => by
    change C (2 * (1 : K)) * X = Chebyshev.U K ((1 : ℕ) : ℤ)
    rw [Nat.cast_one, Chebyshev.U_one, mul_one, C_ofNat]
  | n + 2 => by
    have h : ((n + 2 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast at h
    have hU : Chebyshev.U K ((n + 2 : ℕ) : ℤ) =
        2 * X * Chebyshev.U K ((n + 1 : ℕ) : ℤ) - Chebyshev.U K (n : ℤ) := by
      push_cast
      exact Chebyshev.U_add_two K n
    rw [gegenbauer, gegenbauer_one_eq_U (n + 1), gegenbauer_one_eq_U n, hU]
    have e : C (((n : K) + 2)⁻¹) * C (2 * ((n : K) + 1 + 1)) = 2 := by
      rw [← C_mul, show ((n : K) + 2)⁻¹ * (2 * ((n : K) + 1 + 1)) = 2 by field_simp; ring, C_ofNat]
    have e' : C (((n : K) + 2)⁻¹) * C ((n : K) + 2 * 1) = 1 := by
      rw [← C_mul, show ((n : K) + 2)⁻¹ * ((n : K) + 2 * 1) = 1 by field_simp, C_1]
    linear_combination (X * Chebyshev.U K ((n + 1 : ℕ) : ℤ)) * e - Chebyshev.U K (n : ℤ) * e'

/-- At the cast of a rational `q`, the coefficient `gegenbauerCoeff n q j` is computed in `ℚ`. -/
theorem gegenbauerCoeff_ratCast [CharZero K] (n : ℕ) (q : ℚ) (j : ℕ) :
    gegenbauerCoeff n (q : K) j = ((gegenbauerCoeff n q j : ℚ) : K) := by
  unfold gegenbauerCoeff
  split_ifs
  · rw [ascPochhammer_eval_ratCast]
    push_cast
    ring
  · simp

/-- For a parameter `α` that is the cast of a rational `q`, `C_n^(α) (x)` is the sum of the
monomials with the coefficients `gegenbauerCoeff n q j` computed in `ℚ`, in every field of
characteristic zero. -/
theorem gegenbauer_eval_of_ratCast [CharZero K] {α : K} {q : ℚ} (hq : (q : K) = α) (n : ℕ)
    (x : K) :
    (gegenbauer n α).eval x =
      ∑ j ∈ range (n + 1), ((gegenbauerCoeff n q j : ℚ) : K) * x ^ j := by
  rw [gegenbauer_eval, ← hq]
  simp only [gegenbauerCoeff_ratCast]

/-- The Gegenbauer polynomials with `α = 1/2` are the Legendre polynomials: `C_n^(1/2) = P_n`. -/
theorem gegenbauer_half_eq_legendre : ∀ n : ℕ, gegenbauer n (1 / 2 : ℝ) = legendre n
  | 0 => by simp [gegenbauer]
  | 1 => by
    change C (2 * (1 / 2 : ℝ)) * X = legendre 1
    rw [legendre_one]
    norm_num
  | n + 2 => by
    have h : C ((n : ℝ) + 2) ≠ 0 := C_ne_zero.mpr (by positivity)
    apply mul_left_cancel₀ h
    rw [legendre_add_two, gegenbauer, gegenbauer_half_eq_legendre (n + 1),
      gegenbauer_half_eq_legendre n]
    have e : C ((n : ℝ) + 2) * C (((n : ℝ) + 2)⁻¹) = 1 := by
      rw [← C_mul, mul_inv_cancel₀ (by positivity), C_1]
    have e1 : C (2 * ((n : ℝ) + 1 + 1 / 2)) = C (2 * (n : ℝ) + 3) := by congr 1; ring
    have e2 : C ((n : ℝ) + 2 * (1 / 2)) = C ((n : ℝ) + 1) := by congr 1; ring
    rw [e1, e2]
    linear_combination (C (2 * (n : ℝ) + 3) * X * legendre (n + 1) -
      C ((n : ℝ) + 1) * legendre n) * e

end CAS.Analysis.SpecialFunctions
