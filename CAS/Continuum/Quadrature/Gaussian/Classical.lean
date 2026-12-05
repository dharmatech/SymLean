/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Continuum.Quadrature.Gaussian.ClassicalWeights
public import CAS.Continuum.Quadrature.Gaussian.Nodal

/-!
# Gauss-Jacobi, Gauss-Laguerre and Gauss-Hermite quadrature

The classical weights of `ClassicalWeights` are weights in the sense of `Weight`: the Jacobi
weight `(1 - x) ^ α (1 + x) ^ β` on `[-1, 1]` for `α, β > -1` (`Weight.jacobi`), the generalized
Laguerre weight `x ^ α e^(-x)` on `[0, ∞)` for `α > -1` (`Weight.laguerre`) and the Hermite
weight `e^(-x²)` on `ℝ` (`Weight.hermite`). The general theory then gives, for every `n > 0`, a
Gaussian rule with `n` nodes (`Weight.rule`), whose nodes are the roots of the monic orthogonal
polynomial of degree `n` of the weight (`Weight.Rule.nodal_eq_orthogonalPolynomial`), and the
remainder `f^(2n)(ξ) / (2n)! ∫ pₙ² w` (`Weight.Rule.remainder_orthogonal`) on the whole support,
bounded or not.

* `exists_gaussJacobi`, `exists_gaussLaguerre`, `exists_gaussHermite`: `n` distinct nodes, in
  `(-1, 1)`, in `(0, ∞)` and in `ℝ`, and positive weights, such that the rule integrates every
  polynomial of degree below `2n` exactly against the weight.
* `jacobi_rules_converge`: on the bounded interval `[-1, 1]` every sequence of Gauss-Jacobi rules,
  the `n`-th with `n + 1` nodes, converges for every continuous integrand.

Gauss-Legendre is the Jacobi case `α = β = 0`, since `jacobiWeight 0 0` is the constant `1`
(`jacobiWeight_zero_zero`).

## References

* Gábor Szegő, *Orthogonal Polynomials*, 4th ed., Colloquium Publications 23, American
  Mathematical Society, Providence, 1975, <https://doi.org/10.1090/coll/023>.
* Walter Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University
  Press, Oxford, 2004, <https://doi.org/10.1093/oso/9780198506720.001.0001>.
* NIST Digital Library of Mathematical Functions, §3.5(v) Gauss Quadrature, Version 1.2.8
  (2026-09-15), <https://dlmf.nist.gov/3.5.v>. (3.5.26), (3.5.27) and (3.5.28) for the
  Gauss-Jacobi, Gauss-Laguerre and Gauss-Hermite formulas.
* NIST Digital Library of Mathematical Functions, §18.3 Definitions, Version 1.2.8 (2026-09-15),
  <https://dlmf.nist.gov/18.3>. Table 18.3.1 for the three weights, their intervals and the
  conditions `α, β > -1`.
-/

@[expose] public section

namespace CAS.Continuum

open Polynomial MeasureTheory Set Filter Topology
open scoped BigOperators

variable {α β : ℝ}

namespace Weight

/-- For `α, β > -1` the Jacobi weight `(1 - x) ^ α (1 + x) ^ β` is a weight on `[-1, 1]`. -/
theorem jacobi (hα : -1 < α) (hβ : -1 < β) : Weight (Icc (-1) 1) (jacobiWeight α β) where
  ordConnected := ordConnected_Icc
  interior_nonempty := by
    rw [interior_Icc]
    exact nonempty_Ioo.mpr (by norm_num)
  integrableOn := jacobiWeight_integrableOn_moment hα hβ
  nonneg := jacobiWeight_nonneg
  pos := jacobiWeight_pos

/-- For `α > -1` the generalized Laguerre weight `x ^ α e^(-x)` is a weight on `[0, ∞)`. -/
theorem laguerre (hα : -1 < α) : Weight (Ici 0) (laguerreWeight α) where
  ordConnected := ordConnected_Ici
  interior_nonempty := by
    rw [interior_Ici]
    exact nonempty_Ioi
  integrableOn := laguerreWeight_integrableOn_moment hα
  nonneg := laguerreWeight_nonneg
  pos := laguerreWeight_pos

/-- The Hermite weight `e^(-x²)` is a weight on `ℝ`. -/
theorem hermite : Weight univ hermiteWeight where
  ordConnected := ordConnected_univ
  interior_nonempty := by
    rw [interior_univ]
    exact univ_nonempty
  integrableOn := hermiteWeight_integrableOn_moment
  nonneg x _ := hermiteWeight_nonneg x
  pos x _ := hermiteWeight_pos x

end Weight

/-- **Gauss-Jacobi quadrature.** For `α, β > -1` and `n > 0` there are `n` distinct nodes in
`(-1, 1)` and positive weights such that the rule integrates every polynomial of degree below `2n`
exactly against `(1 - x) ^ α (1 + x) ^ β` on `[-1, 1]`. -/
theorem exists_gaussJacobi (hα : -1 < α) (hβ : -1 < β) (n : ℕ) (hn : 0 < n) :
    ∃ nodes weights : Fin n → ℝ, Function.Injective nodes ∧ (∀ i, nodes i ∈ Ioo (-1) 1) ∧
      (∀ i, 0 < weights i) ∧ ∀ p : ℝ[X], p.natDegree < 2 * n →
        ∑ i, weights i * p.eval (nodes i) = ∫ x in Icc (-1) 1, p.eval x * jacobiWeight α β x :=
  let rule := (Weight.jacobi hα hβ).rule n hn
  ⟨rule.nodes, rule.weights, rule.injective, fun i ↦ by simpa using rule.mem_interior i,
    rule.positive, rule.exact⟩

/-- **Gauss-Laguerre quadrature.** For `α > -1` and `n > 0` there are `n` distinct positive nodes
and positive weights such that the rule integrates every polynomial of degree below `2n` exactly
against `x ^ α e^(-x)` on `[0, ∞)`. -/
theorem exists_gaussLaguerre (hα : -1 < α) (n : ℕ) (hn : 0 < n) :
    ∃ nodes weights : Fin n → ℝ, Function.Injective nodes ∧ (∀ i, 0 < nodes i) ∧
      (∀ i, 0 < weights i) ∧ ∀ p : ℝ[X], p.natDegree < 2 * n →
        ∑ i, weights i * p.eval (nodes i) = ∫ x in Ici 0, p.eval x * laguerreWeight α x :=
  let rule := (Weight.laguerre hα).rule n hn
  ⟨rule.nodes, rule.weights, rule.injective,
    fun i ↦ by simpa using rule.mem_interior i, rule.positive, rule.exact⟩

/-- **Gauss-Hermite quadrature.** For `n > 0` there are `n` distinct nodes and positive weights
such that the rule integrates every polynomial of degree below `2n` exactly against `e^(-x²)` on
`ℝ`. -/
theorem exists_gaussHermite (n : ℕ) (hn : 0 < n) :
    ∃ nodes weights : Fin n → ℝ, Function.Injective nodes ∧ (∀ i, 0 < weights i) ∧
      ∀ p : ℝ[X], p.natDegree < 2 * n →
        ∑ i, weights i * p.eval (nodes i) = ∫ x, p.eval x * hermiteWeight x := by
  let rule := Weight.hermite.rule n hn
  refine ⟨rule.nodes, rule.weights, rule.injective, rule.positive, fun p hp ↦ ?_⟩
  rw [rule.exact p hp, Weight.integral_apply, setIntegral_univ]

/-- The Gauss-Jacobi rules converge: for `α, β > -1`, every sequence of Gaussian rules for the
Jacobi weight on `[-1, 1]`, the `n`-th with `n + 1` nodes, converges to
`∫_{-1}^1 f (1 - x) ^ α (1 + x) ^ β` for every `f` continuous on `[-1, 1]`. -/
theorem jacobi_rules_converge (hα : -1 < α) (hβ : -1 < β)
    (rules : ∀ n : ℕ, (Weight.jacobi hα hβ).Rule (n + 1)) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    Tendsto (fun n ↦ (rules n).value f) atTop
      (𝓝 (∫ x in Icc (-1) 1, f x * jacobiWeight α β x)) :=
  Weight.Rule.tendsto_value subset_rfl rules hf

end CAS.Continuum
