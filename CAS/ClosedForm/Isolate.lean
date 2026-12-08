/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.ClosedForm.Canonical
public import CAS.Polynomial.Quadratic
public import CAS.Polynomial.Sparse.CoefficientIn

/-!
# Solving one equation for one unknown, with the other symbols as parameters

`isolate lhs rhs x` solves the equation `lhs = rhs` for the variable `x` when it is of degree 1
or 2 in `x`, every other symbol a parameter. It returns the roots, which do not mention `x`, and
the conditions they need: expressions that must be nonzero and expressions that must be
nonnegative. `isolate_sound` proves that wherever the conditions hold, the equation holds exactly
when `x` is one of the roots, so the roots are all the solutions and nothing else.

`lhs - rhs` is compiled over its atom table with `Canonical.compile`, into one numerator over one
denominator, polynomials with rational coefficients in the atoms (the variables, and subterms
such as `sin a` or `sqrt u`), with the conditions under which the fraction has the value of
`lhs - rhs` and its denominator is nonzero. Under them the equation holds exactly when the
numerator vanishes. The numerator, read with `coefficientIn` as a polynomial in the atom `x`
with coefficients in the other atoms, gives the roots:

* degree 1, `c₁ x + c₀`: `x = -c₀ / c₁`, which needs `c₁ ≠ 0`;
* degree 2, `c₂ x² + c₁ x + c₀`: `x = (-c₁ ± √(c₁² - 4 c₂ c₀)) / (2 c₂)`, which needs `c₂ ≠ 0` and
  a nonnegative discriminant (`CAS.Polynomial.quadratic_eq_zero_iff_sqrt`).

An `x` inside an atom, as in `sin x`, is refused: inverting a function is not attempted.

## Main definitions

* `Isolated`: roots with their nonzero and nonnegative conditions.
* `isolate`: the search, as a function that a program can call.

## Main results

* `isolate_sound`: where the conditions hold, `lhs = rhs` exactly when `x` is one of the roots.
* `isolate_roots`: no root mentions `x`.

## Implementation notes

The roots and the discriminant are put through `canonicalForm`, and the conditions it records are
kept among the nonzero conditions, so that the theorem speaks about the expressions returned. The
presentation-only `Expr.displayNormalForm` is left to the caller's display, since no theorem
relates its output to its input.

The search proposes and a check decides where a proof would cost more than the check: the atom
table is asked for the position of `x` and the entry found is compared with `x`, and the roots are
checked not to mention `x` before they are returned. Neither check fails on the outputs of the
search, but the theorems need no property of `List.finIdxOf?` or of `canonicalForm` to hold.

The conditions of the compilation (a divisor of a sum is nonzero) can mention `x`: `1 / x = b`
records `x ≠ 0`. Such a condition is sufficient but not always necessary, since with Lean's total
division `1 / x = b ↔ x = 1 / b` for all real `x` and `b`, and a statement over every `x` must
then keep it as a hypothesis on `x`.
-/

@[expose] public section

namespace CAS.Verified.Expr.Alg

open Canonical
open CAS.Polynomial.Sparse.Multivariate (coefficientIn degreeIn le_degreeIn
  coefficientIn_eq_nil_of_degreeIn_lt mvPolyVal_eq_sum_coefficientIn_of_lt)

/-- The roots of an equation for one unknown, with the conditions under which they are exactly its
solutions. -/
structure Isolated (ι : Type*) where
  /-- The roots, which do not mention the unknown. -/
  roots : List (Verified.Expr ι)
  /-- Expressions that must be nonzero. -/
  nonzero : List (Verified.Expr ι)
  /-- Expressions that must be nonnegative. -/
  nonneg : List (Verified.Expr ι)

namespace Isolate

/-- The coefficient of `x_i ^ d` in `num`, in canonical form. -/
def coefficient {k : Nat} (i : Fin k) (num : MvPoly k) (d : Nat) : MvPoly k :=
  mvNormalize (coefficientIn i d num)

/-- The canonical coefficient has the value of the coefficient. -/
theorem mvPolyVal_coefficient {k : Nat} (x : ℝ^k) (i : Fin k) (num : MvPoly k) (d : Nat) :
    mvPolyVal x (coefficient i num d) = mvPolyVal x (coefficientIn i d num) :=
  mvPolyVal_normalize x _

/-- Whether every coefficient of `num` in `x_i` of degree 3 or more is zero. -/
def atMostQuadratic {k : Nat} (i : Fin k) (num : MvPoly k) : Bool :=
  (List.range (degreeIn i num + 1)).all fun d ↦ decide (d < 3) || (coefficient i num d).isEmpty

/-- The degree of `num` in `x_i` after its coefficients are put in canonical form, for messages. -/
def degree {k : Nat} (i : Fin k) (num : MvPoly k) : Nat :=
  (List.range (degreeIn i num + 1)).foldl
    (fun deg d ↦ if (coefficient i num d).isEmpty then deg else d) 0

/-- Whether the first term of the leading coefficient of `num` in `x_i`, of degree 2 or 1, is
negative. The numerator is negated when it is, so that a condition reads `a ≠ 0` rather than
`-a ≠ 0`. -/
def leadingNegative {k : Nat} (i : Fin k) (num : MvPoly k) : Bool :=
  match coefficient i num 2, coefficient i num 1 with
  | (q, _) :: _, _ => decide (q < 0)
  | [], (q, _) :: _ => decide (q < 0)
  | [], [] => false

/-- A polynomial with no coefficient of degree 3 or more in `x_i` is `c₂ x_i² + c₁ x_i + c₀`. -/
theorem mvPolyVal_eq_of_atMostQuadratic {k : Nat} (x : ℝ^k) (i : Fin k) {num : MvPoly k}
    (h : atMostQuadratic i num = true) :
    mvPolyVal x num = mvPolyVal x (coefficient i num 2) * x.ofLp i ^ 2 +
      mvPolyVal x (coefficient i num 1) * x.ofLp i + mvPolyVal x (coefficient i num 0) := by
  rw [mvPolyVal_eq_sum_coefficientIn_of_lt x i (3 + degreeIn i num) num
    fun term hterm ↦ by have := le_degreeIn i num term hterm; omega, Finset.sum_range_add]
  have htail : ∑ j ∈ Finset.range (degreeIn i num),
      mvPolyVal x (coefficientIn i (3 + j) num) * x.ofLp i ^ (3 + j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : 3 + j ≤ degreeIn i num
    · have hall := List.all_eq_true.mp h (3 + j) (List.mem_range.mpr (by omega))
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hall
      rcases hall with hlt | hempty
      · omega
      · rw [← mvPolyVal_coefficient, List.isEmpty_iff.mp hempty]
        simp [mvPolyVal]
    · rw [coefficientIn_eq_nil_of_degreeIn_lt (by omega)]
      simp [mvPolyVal]
  rw [htail, add_zero]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, mvPolyVal_coefficient]
  ring

/-- The root of `c₁ x + c₀ = 0`, `-c₀ / c₁` in canonical form, with its conditions: `c₁ ≠ 0`, split
into factors, and the conditions of the canonical form. -/
def linear {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (c₀ c₁ : MvPoly table.length) : Isolated ι :=
  let root := canonicalForm (.div (.neg (render table c₀)) (render table c₁))
  { roots := [root.expr]
    nonzero := nonvanishingObligations (render table c₁) ++ root.nonzero
    nonneg := [] }

/-- Where its conditions hold, `c₁ X + c₀ = 0` exactly when `X` is the root. -/
theorem linear_sound {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (ρ : ι → ℝ) (c₀ c₁ : MvPoly table.length) (hnz : SideHolds ρ (linear table c₀ c₁).nonzero)
    (X : ℝ) :
    mvPolyVal (atomPoint table ρ) c₁ * X + mvPolyVal (atomPoint table ρ) c₀ = 0 ↔
      ∃ root ∈ (linear table c₀ c₁).roots, X = root.eval ρ := by
  dsimp only [linear] at hnz ⊢
  have hc₁ := eval_ne_zero_of_nonvanishingObligations ρ _ hnz.append_left
  rw [eval_render] at hc₁
  have hroot := eval_canonicalForm ρ _ hnz.append_right
  simp only [List.mem_singleton, exists_eq_left, hroot, eval, eval_render]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp
    ring

/-- The roots of `c₂ x² + c₁ x + c₀ = 0`, `(-c₁ ± √(c₁² - 4 c₂ c₀)) / (2 c₂)` in canonical form,
with their conditions: `c₂ ≠ 0`, split into factors, the conditions of the canonical forms, and
the discriminant nonnegative. -/
def quadratic {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (c₀ c₁ c₂ : MvPoly table.length) : Isolated ι :=
  let a := render table c₂
  let b := render table c₁
  let c := render table c₀
  let disc := canonicalForm (.sub (.pow b 2) (.mul (.mul (.nat 4) a) c))
  let plus := canonicalForm (.div (.add (.neg b) (.sqrt disc.expr)) (.mul (.nat 2) a))
  let minus := canonicalForm (.div (.sub (.neg b) (.sqrt disc.expr)) (.mul (.nat 2) a))
  { roots := [plus.expr, minus.expr]
    nonzero := nonvanishingObligations a ++ disc.nonzero ++ plus.nonzero ++ minus.nonzero
    nonneg := [disc.expr] }

/-- Where their conditions hold, `c₂ X² + c₁ X + c₀ = 0` exactly when `X` is one of the roots. -/
theorem quadratic_sound {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (ρ : ι → ℝ) (c₀ c₁ c₂ : MvPoly table.length)
    (hnz : SideHolds ρ (quadratic table c₀ c₁ c₂).nonzero)
    (hnn : ∀ c ∈ (quadratic table c₀ c₁ c₂).nonneg, 0 ≤ c.eval ρ) (X : ℝ) :
    mvPolyVal (atomPoint table ρ) c₂ * X ^ 2 + mvPolyVal (atomPoint table ρ) c₁ * X +
        mvPolyVal (atomPoint table ρ) c₀ = 0 ↔
      ∃ root ∈ (quadratic table c₀ c₁ c₂).roots, X = root.eval ρ := by
  dsimp only [quadratic] at hnz hnn ⊢
  have hc₂ := eval_ne_zero_of_nonvanishingObligations ρ _ hnz.append_left.append_left.append_left
  rw [eval_render] at hc₂
  have hdisc := eval_canonicalForm ρ _ hnz.append_left.append_left.append_right
  have hplus := eval_canonicalForm ρ _ hnz.append_left.append_right
  have hminus := eval_canonicalForm ρ _ hnz.append_right
  simp only [eval, eval_render, Nat.cast_ofNat] at hdisc hplus hminus
  have hd := hnn _ (List.mem_singleton_self _)
  rw [hdisc] at hd hplus hminus
  have key := CAS.Polynomial.quadratic_eq_zero_iff_sqrt _ (mvPolyVal (atomPoint table ρ) c₁)
    (mvPolyVal (atomPoint table ρ) c₀) X hc₂ (by unfold discrim; linarith)
  unfold discrim at key
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
    hplus, hminus]
  rw [← key, sq]

/-- Solve the polynomial equation `num = 0` for `x_i`, for degree 1 or 2. -/
def solveIn {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (i : Fin table.length) (num : MvPoly table.length) : Except String (Isolated ι) :=
  if atMostQuadratic i num then
    if (coefficient i num 2).isEmpty then
      if (coefficient i num 1).isEmpty then
        .error "the unknown cancels out of the equation"
      else
        .ok (linear table (coefficient i num 0) (coefficient i num 1))
    else
      .ok (quadratic table (coefficient i num 0) (coefficient i num 1) (coefficient i num 2))
  else
    .error s!"the equation has degree {degree i num} in the unknown; isolate takes degree 1 or 2"

/-- Where the conditions of `solveIn` hold, `num = 0` exactly when `x_i` is one of the roots. -/
theorem solveIn_sound {ι : Type*} [DecidableEq ι] [Ord ι] (table : List (Verified.Expr ι))
    (i : Fin table.length) (num : MvPoly table.length) {r : Isolated ι}
    (h : solveIn table i num = .ok r) (ρ : ι → ℝ) (hnz : SideHolds ρ r.nonzero)
    (hnn : ∀ c ∈ r.nonneg, 0 ≤ c.eval ρ) :
    mvPolyVal (atomPoint table ρ) num = 0 ↔
      ∃ root ∈ r.roots, (atomPoint table ρ).ofLp i = root.eval ρ := by
  unfold solveIn at h
  -- `split_ifs` closes the two branches that return an error.
  split_ifs at h with hquad h₂ h₁
  · cases h
    rw [mvPolyVal_eq_of_atMostQuadratic _ i hquad, List.isEmpty_iff.mp h₂]
    simp only [mvPolyVal, zero_mul, zero_add]
    exact linear_sound table ρ _ _ hnz _
  · cases h
    rw [mvPolyVal_eq_of_atMostQuadratic _ i hquad]
    exact quadratic_sound table ρ _ _ _ hnz hnn _

end Isolate

/-- Solve `lhs = rhs` for `x`, the other symbols as parameters, when the equation has degree 1
or 2 in `x`: the roots, and the conditions under which they are exactly the solutions
(`isolate_sound`). An error says why there are none. -/
def isolate {ι : Type*} [DecidableEq ι] [Ord ι] (lhs rhs : Verified.Expr ι) (x : ι) :
    Except String (Isolated ι) :=
  let expr : Verified.Expr ι := .sub lhs rhs
  let table := atoms expr
  if table.any fun atom ↦ atom.containsVar x && decide (atom ≠ .var x) then
    .error "the unknown occurs inside a function, which isolate does not invert"
  else
    match table.finIdxOf? (.var x) with
    | none => .error "the unknown does not occur in the equation"
    | some i =>
        if table.get i = .var x then
          let fraction := compile table expr
          let num :=
            if Isolate.leadingNegative i fraction.num then mvSub [] fraction.num
            else fraction.num
          match Isolate.solveIn table i num with
          | .error message => .error message
          | .ok solved =>
              let result : Isolated ι :=
                { solved with
                  nonzero := cleanSide (fraction.nonzero ++ fraction.divisors ++ solved.nonzero) }
              if result.roots.all fun root ↦ !root.containsVar x then .ok result
              else .error "a root mentions the unknown"
        else
          .error "the atom table does not have the unknown where it was found"

/-- Where the nonzero and nonnegative conditions of `isolate` hold, `lhs = rhs` holds exactly when
`x` is one of the roots. -/
theorem isolate_sound {ι : Type*} [DecidableEq ι] [Ord ι] {lhs rhs : Verified.Expr ι} {x : ι}
    {r : Isolated ι} (h : isolate lhs rhs x = .ok r) (ρ : ι → ℝ)
    (hnz : SideHolds ρ r.nonzero) (hnn : ∀ c ∈ r.nonneg, 0 ≤ c.eval ρ) :
    lhs.eval ρ = rhs.eval ρ ↔ ∃ root ∈ r.roots, ρ x = root.eval ρ := by
  dsimp only [isolate] at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i i _
  split at h
  swap
  · cases h
  rename_i hget
  split at h
  · cases h
  rename_i solved hsolved
  split at h
  swap
  · cases h
  cases h
  have hside := sideHolds_of_cleanSide hnz
  have hvalue := eval_compile _ ρ (nodup_atoms _) (.sub lhs rhs) (fun _ h ↦ mem_atoms h)
    hside.append_left.append_left
  have hden := den_ne_zero_of_compile _ ρ (.sub lhs rhs) hside.append_left.append_right
  have hcore := Isolate.solveIn_sound _ i _ hsolved ρ hside.append_right hnn
  have hx : (atomPoint (atoms (.sub lhs rhs)) ρ).ofLp i = ρ x := by
    change ((atoms (.sub lhs rhs)).get i).eval ρ = ρ x
    rw [hget]
    rfl
  rw [hx] at hcore
  rw [← hcore, ← sub_eq_zero]
  change (Verified.Expr.sub lhs rhs).eval ρ = 0 ↔ _
  rw [← hvalue, div_eq_zero_iff, or_iff_left hden]
  split
  · rw [mvPolyVal_sub]
    simp [mvPolyVal]
  · rfl

/-- The roots of `isolate` do not mention `x`. -/
theorem isolate_roots {ι : Type*} [DecidableEq ι] [Ord ι] {lhs rhs : Verified.Expr ι} {x : ι}
    {r : Isolated ι} (h : isolate lhs rhs x = .ok r) :
    ∀ root ∈ r.roots, root.containsVar x = false := by
  dsimp only [isolate] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  swap
  · cases h
  split at h
  · cases h
  split at h
  swap
  · cases h
  rename_i hall
  cases h
  intro root hroot
  simpa using List.all_eq_true.mp hall root hroot

end CAS.Verified.Expr.Alg
