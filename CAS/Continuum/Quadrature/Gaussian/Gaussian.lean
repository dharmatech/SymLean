/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Continuum.Quadrature.Gaussian.Roots

/-!
# Existence of Gaussian quadrature

For a weight `w` on an interval `S`, finite or infinite (`Weight`), and every `n > 0`,
`Weight.exists_gaussian_quadrature` gives `n` distinct nodes in the interior of `S` and positive
weights such that the rule integrates every polynomial of degree at most `2n - 1` exactly against
`w` on `S`. The nodes are the roots of the monic orthogonal polynomial of degree `n`, and the
weights are the integrals of the Lagrange cardinal polynomials, the Christoffel numbers.
`exists_gaussian_quadrature` is the case of a weight continuous and strictly positive on
`[a, b]`, `a < b`, with nodes in `(a, b)`.

## References

* Carl Friedrich Gauss, "Methodus nova integralium valores per approximationem inveniendi",
  *Commentationes Societatis Regiae Scientiarum Gottingensis Recentiores* 3 (1816), pp. 39-76,
  <https://archive.org/details/bub_gb_J6S9H_VYVn4C>.
* Elwin Bruno Christoffel, "Über die Gaußische Quadratur und eine Verallgemeinerung
  derselben", *Journal für die reine und angewandte Mathematik* 55 (1858), pp. 61-82,
  <https://doi.org/10.1515/crll.1858.55.61>.
* Gábor Szegő, *Orthogonal Polynomials*, 4th ed., Colloquium Publications 23, American
  Mathematical Society, Providence, 1975, <https://doi.org/10.1090/coll/023>.
* Walter Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University
  Press, Oxford, 2004, <https://doi.org/10.1093/oso/9780198506720.001.0001>.
* G. W. Stewart, *Afternotes on Numerical Analysis*, SIAM, Philadelphia, 1996,
  <https://doi.org/10.1137/1.9781611971491>. Lecture 23, which writes `G_n` with the `n + 1` nodes
  `x_0, …, x_n`.
-/

@[expose] public section

namespace CAS.Continuum

open Polynomial Set

noncomputable section

/-- A monic polynomial `p` of degree `n` that splits over `ℝ` and is squarefree has `n` distinct
roots: some injective `nodes : Fin n → ℝ` consists of roots of `p` and has nodal polynomial
equal to `p` itself. -/
theorem exists_nodes_of_monic_splits_squarefree (p : ℝ[X]) (hp : p.Monic)
    (hsplit : p.Splits) (hsquare : Squarefree p) (n : ℕ)
    (hdegree : p.natDegree = n) :
    ∃ nodes : Fin n → ℝ, Function.Injective nodes ∧
      (∀ i, p.IsRoot (nodes i)) ∧ Lagrange.nodal Finset.univ nodes = p := by
  classical
  let s := p.roots.toFinset
  have hnodup : p.roots.Nodup := nodup_roots (PerfectField.separable_iff_squarefree.mpr hsquare)
  have hcard : s.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, ← hsplit.natDegree_eq_card_roots, hdegree]
  let e : s ≃ Fin n := s.equivFinOfCardEq hcard
  let nodes : Fin n → ℝ := fun i ↦ (e.symm i).val
  have hinj : Function.Injective nodes := Subtype.val_injective.comp e.symm.injective
  have hroot : ∀ i, p.IsRoot (nodes i) := fun i ↦
    (mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp (e.symm i).property)
  refine ⟨nodes, hinj, hroot, ?_⟩
  apply eq_of_degree_le_of_eval_finset_eq s
  · simp [Lagrange.degree_nodal, hcard]
  · simp [Lagrange.degree_nodal, degree_eq_natDegree hp.ne_zero, hdegree]
  · rw [Lagrange.nodal_monic, hp]
  · intro x hx
    rw [show x = nodes (e ⟨x, hx⟩) by simp [nodes], Lagrange.eval_nodal_at_node (Finset.mem_univ _)]
    exact (hroot _).symm

/-- Gaussian quadrature with `n > 0` nodes exists for every weight `w` on an interval `S`, finite
or infinite: `n` distinct nodes in the interior of `S`, positive weights, and exactness against `w`
on `S` for every polynomial of degree below `2n`. The nodes are the roots of the monic orthogonal
polynomial `p_n` of the weight and the weights the Christoffel numbers. -/
theorem Weight.exists_gaussian_quadrature {S : Set ℝ} {w : ℝ → ℝ} (hw : Weight S w) (n : ℕ)
    (hn : 0 < n) :
    ∃ nodes : Fin n → ℝ, Function.Injective nodes ∧
      (∀ i, nodes i ∈ interior S) ∧
      (∀ i, 0 < interpolatoryWeight hw.integral nodes i) ∧
      ∀ p : ℝ[X], p.natDegree < 2 * n →
        interpolatoryValue hw.integral nodes p = hw.integral p := by
  let p := hw.orthogonalPolynomial n
  have hp : p.Monic := orthogonalPolynomial_monic hw.integral hw.integral_square_pos n
  have hd : p.degree = n := orthogonalPolynomial_degree hw.integral hw.integral_square_pos n
  have horth : ∀ q : ℝ[X], q.degree < p.degree → hw.integral (p * q) = 0 := fun q hq ↦
    orthogonalPolynomial_orthogonal hw.integral hw.integral_square_pos n q (by rwa [← hd])
  obtain ⟨nodes, hinj, hroot, hnodal⟩ := exists_nodes_of_monic_splits_squarefree
    p hp (hw.orthogonal_splits p hp.ne_zero horth)
    (orthogonal_squarefree hw.integral hw.integral_square_pos p hp.ne_zero horth) n
    (orthogonalPolynomial_natDegree hw.integral hw.integral_square_pos n)
  have horth' : ∀ q : ℝ[X], q.natDegree < n →
      hw.integral (Lagrange.nodal Finset.univ nodes * q) = 0 :=
    fun q hq ↦ hnodal ▸ horth q (hd ▸ degree_le_natDegree.trans_lt (by exact_mod_cast hq))
  exact ⟨nodes, hinj, fun i ↦ hw.orthogonal_root_mem_interior p hp.ne_zero horth (hroot i),
    gaussian_weight_pos hn _ nodes hinj horth' hw.integral_square_pos,
    gaussian_exact _ nodes hinj horth'⟩

/-- Gaussian quadrature with `n > 0` nodes exists for every continuous strictly positive
weight on `[a, b]`, `a < b`: `n` distinct nodes in `(a, b)`, positive weights, and exactness
against `w` for every polynomial of degree below `2n`. The nodes are the roots of the monic
orthogonal polynomial `p_n` and the weights the Christoffel numbers. This is
`Weight.exists_gaussian_quadrature` for the weight `Weight.of_pos` on `[a, b]`. -/
theorem exists_gaussian_quadrature {a b : ℝ} (hab : a < b)
    (w : ℝ → ℝ) (hw : ContinuousOn w (uIcc a b))
    (hwpos : ∀ x ∈ Icc a b, 0 < w x) (n : ℕ) (hn : 0 < n) :
    ∃ nodes : Fin n → ℝ, Function.Injective nodes ∧
      (∀ i, nodes i ∈ Ioo a b) ∧
      (∀ i, 0 < interpolatoryWeight (polynomialIntegral a b w hw) nodes i) ∧
      ∀ p : ℝ[X], p.natDegree < 2 * n →
        interpolatoryValue (polynomialIntegral a b w hw) nodes p =
          polynomialIntegral a b w hw p := by
  have hw' := Weight.of_pos hab hw hwpos
  rw [polynomialIntegral_eq_integral hab.le hw', ← interior_Icc]
  exact hw'.exists_gaussian_quadrature n hn

end
end CAS.Continuum
