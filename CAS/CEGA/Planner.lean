/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.CEGA.Check
public import CAS.CEGA.Query
public import CAS.Continuum.Interval.Rational.Meet

/-!
# The derivative routes of the box planner over any FloatLib backend

How does a query that computes with a FloatLib backend, such as the intervals of an IEEE format,
prove a bound that natural interval evaluation never reaches, such as `1 + 2 * y ≤ exp (2 * y)` on
`[0, 1/2]`, which is an equality at `y = 0`?

The exact planner of `CAS.CEGA.Query` has two routes for this, a face reduction along a coordinate
whose partial derivative keeps one sign and the centered mean-value form, whose certificates
(`CertifiedEvalRegistry.faceReductionAttempt`, `CertifiedEvalRegistry.centeredFormAttempt`) take
any enclosures of the expression, of its partial derivatives and of its validity conditions. Only
its search is tied to the rational registry. `plan?` is that search over the enclosures that a
backend computes (`Check.enclose?`), for any backend of `Check.Endpoints`: it encloses the
symbolic partial derivatives with the backend, reduces the box to the two faces of a coordinate
whose derivative enclosure keeps one sign and reruns itself on each face, forms the centered
mean-value form when no coordinate has such a derivative, and intersects the result with the
natural enclosure. A face reduction ends at
points, where the backend computes the expression from exact inputs, so a bound that is attained
at a corner is proved when the backend is exact there: an IEEE format evaluates
`1 + 2 * y - exp (2 * y)` at `y = 0` as exactly `0`, since each of its operations rounds an exact
rational result outward and a number of the format rounds to itself.

## Main definitions

* `EnclosureAttempt.meet`: the intersection of two enclosures of one function.
* `Check.validOn?`: the analytic validity of an expression on a box, from enclosures of its
  validity conditions that exclude zero or are positive.
* `Check.partial?`: the enclosure of a symbolic partial derivative.
* `Check.faces?`, `Check.centered?`: the face reduction and the centered form on enclosures of the
  backend.
* `Check.round?`: an enclosure rounded outward into the ends of the backend.
* `Check.plan?`: the planner with `fuel` nested face reductions, which stops refining an
  enclosure that passes a caller's test.

## Main results

* `Check.plan?_isSome_iff`: the planner has a result exactly when the natural evaluation has one.
* `Check.exists_decode_of_plan?`: the interval of a result is the reading, as rationals, of an
  interval of the backend's ends.

## Implementation notes

Every certificate is one of the exact planner's: `faceReductionAttempt` with
`memReal_hull_of_signed_partial`, and `centeredFormAttempt` with
`exists_mem_boxDomain_eval_eq_add_sum`. They are proved once for every enclosure, so this module
proves no new analytic fact; it proves validity from enclosures (`Check.validOn?`) and the two
results above. The routes run on `Verified.Expr.simplify expr`, under the gates of the exact
planner (`derivativeRoutesApply`, `reducibleCoordinates`, `centeredFormApplies`), so the admission
budget `cega.maxFaceReductions` bounds both planners in the same way. The centered form adds and
multiplies the rational ends of its parts exactly, and each level of `plan?` rounds its result
outward into the backend (`Check.round?`), so that the ends of every result are ends of the
backend: for an IEEE format, numbers of the format. A number of the format rounds to itself, so
the rounding loses nothing on a result whose ends are already such numbers. The previews of the
exact planner are not needed: a level intersects its enclosures instead of ranking them. It tries
the centered form only when no face reduction applies, since a reduction along every monotone
coordinate ends at points and is then at least as sharp, and on the many small pieces of a
subdivided query that saves most of the work.

## Scope

The planner is the exact planner's derivative routes and its natural evaluation on the backend.
It does not have the registry's affine, hyperbolic and `exp (log _)` routes, and it subdivides the
box only where its caller does (`CAS.CEGA.encloseBoxFloat?`). A bound attained at a point where
the value of the expression is not an end of the backend, such as `x * y ≤ 1 / 784` on
`[0, 1/28] ^ 2` in a binary format, is not proved: the smallest end that encloses the value is
above it.

## References

* Eldon Hansen, "Global Optimization Using Interval Analysis - The Multi-Dimensional Case",
  *Numerische Mathematik* 34 (1980), pp. 247-270, <https://doi.org/10.1007/BF01396702>.
  Section 9 for the monotonicity test.
* Ramon E. Moore, R. Baker Kearfott and Michael J. Cloud, *Introduction to Interval Analysis*,
  SIAM, Philadelphia, 2009, <https://doi.org/10.1137/1.9780898717716>. Chapter 6 for centered
  forms.
-/

@[expose] public section

open FloatLib.Numerics hiding RationalInterval
open FloatLib.Numerics.Interval
open CAS.Certificate CAS.Continuum CAS.Continuum.RationalInterval

namespace CAS.Continuum.RationalInterval.EnclosureAttempt

/-- The intersection of two enclosures of one function on one domain (`RationalInterval.meet`):
both contain every value of the function, so their meet does. -/
def meet {α : Type*} {s : Set α} {fn : α → ℝ} (a b : EnclosureAttempt α s fn) :
    EnclosureAttempt α s fn where
  interval := a.interval.meet b.interval
  sound := fun _ hx ↦ memReal_meet (a.memReal hx) (b.memReal hx)
  steps := a.steps ++ b.steps

end CAS.Continuum.RationalInterval.EnclosureAttempt

namespace CAS.CEGA.Check

open CertifiedEvalRegistry

variable {n : ℕ} (endpoints : Endpoints) (config : Backend.Config)

/-! ## Validity from enclosures -/

/-- A proof that every expression of `exprs` is nonzero on the box `box`, from an enclosure of
each by the backend that lies strictly on one side of zero; `none` when one has no enclosure or
an enclosure that meets zero. -/
noncomputable def nonzeroOn? (box : Fin n → RationalInterval) :
    (exprs : List (Verified.Expr (Fin n))) →
      Option (PLift (∀ x ∈ boxDomain box, ∀ d ∈ exprs, d.eval (fun j ↦ x j) ≠ 0))
  | [] => some ⟨fun _ _ _ h ↦ absurd h List.not_mem_nil⟩
  | d :: rest => do
    let a ← enclose? endpoints config box d
    let tail ← nonzeroOn? box rest
    if hsign : 0 < a.interval.lo ∨ a.interval.hi < 0 then
      pure ⟨fun x hx target htarget ↦ by
        rcases List.mem_cons.mp htarget with rfl | htarget
        · obtain ⟨hlo, hhi⟩ := a.memReal hx
          rcases hsign with hpos | hneg
          · exact (lt_of_lt_of_le (by exact_mod_cast hpos) hlo).ne'
          · exact (lt_of_le_of_lt hhi (by exact_mod_cast hneg)).ne
        · exact tail.down x hx target htarget⟩
    else none

/-- A proof that every expression of `exprs` is positive on the box `box`, from an enclosure of
each by the backend with a positive lower end; `none` otherwise. -/
noncomputable def positiveOn? (box : Fin n → RationalInterval) :
    (exprs : List (Verified.Expr (Fin n))) →
      Option (PLift (∀ x ∈ boxDomain box, ∀ d ∈ exprs, 0 < d.eval (fun j ↦ x j)))
  | [] => some ⟨fun _ _ _ h ↦ absurd h List.not_mem_nil⟩
  | d :: rest => do
    let a ← enclose? endpoints config box d
    let tail ← positiveOn? box rest
    if hpos : 0 < a.interval.lo then
      pure ⟨fun x hx target htarget ↦ by
        rcases List.mem_cons.mp htarget with rfl | htarget
        · exact lt_of_lt_of_le (by exact_mod_cast hpos) (a.memReal hx).1
        · exact tail.down x hx target htarget⟩
    else none

/-- The analytic validity of `expr` at every point of the box `box`, which the derivative routes
need: the conditions of `Verified.Expr.validityRequirements`, the nonzero ones by `nonzeroOn?`
and the positive ones by `positiveOn?`, joined by
`Verified.Expr.ValidityRequirements.validAt_of_holds`. -/
noncomputable def validOn? (box : Fin n → RationalInterval) (expr : Verified.Expr (Fin n)) :
    Option (CertificateRoute (∀ x, x ∈ boxDomain box → expr.ValidAt fun j ↦ x j)) := do
  let nonzero ← nonzeroOn? endpoints config box expr.validityRequirements.nonzero
  let positive ← positiveOn? endpoints config box expr.validityRequirements.positive
  pure
    { cert := fun x hx ↦ Verified.Expr.ValidityRequirements.validAt_of_holds _ expr
        ⟨nonzero.down x hx, positive.down x hx⟩ }

/-! ## The derivative routes -/

/-- The enclosure by the backend of the symbolic partial derivative `expr.diff i` on the box
`box`, computed on its simplification (`simplifiedPartial`) and transported back. -/
noncomputable def partial? (box : Fin n → RationalInterval) (expr : Verified.Expr (Fin n))
    (i : Fin n) :
    Option (EnclosureAttempt (ℝ^n) (boxDomain box) (fun x ↦ (expr.diff i).eval fun j ↦ x j)) :=
  (enclose? endpoints config box (simplifiedPartial expr i)).map
    (transportPartialAttempt (ρ := fun (x : ℝ^n) j ↦ x j)
      fun ρ ↦ Verified.Expr.eval_simplify ρ (expr.diff i))

/-- The face reduction along the first coordinate of `reducibleCoordinates box expr` whose partial
derivative has an enclosure by the backend with one sign: the hull of the enclosures `sub` of
`expr` on the two faces of that coordinate (`faceReductionAttempt`). `validity` is the analytic
validity of `expr` on the box. `none` when no coordinate has such an enclosure with both faces
enclosed. -/
noncomputable def faces? (box : Fin n → RationalInterval) (expr : Verified.Expr (Fin n))
    (sub : (face : Fin n → RationalInterval) →
      Option (EnclosureAttempt (ℝ^n) (boxDomain face) (fun x ↦ expr.eval fun j ↦ x j)))
    (validity : CertificateRoute (∀ x, x ∈ boxDomain box → expr.ValidAt fun j ↦ x j)) :
    Option (EnclosureAttempt (ℝ^n) (boxDomain box) (fun x ↦ expr.eval fun j ↦ x j)) :=
  (reducibleCoordinates box expr).findSome? fun i ↦ do
    let derivative ← partial? endpoints config box expr i
    if hsign : 0 ≤ derivative.interval.lo ∨ derivative.interval.hi ≤ 0 then
      let lower ← sub (faceBox box i (box i).lo)
      let upper ← sub (faceBox box i (box i).hi)
      pure (faceReductionAttempt box expr i validity derivative lower upper hsign)
    else none

/-- The centered mean-value form of `expr` on the box `box` (`centeredFormAttempt`), with the
enclosures by the backend of the partial derivatives along the coordinates that are not degenerate
and of `expr` at the midpoint of the box. `validity` is the analytic validity of `expr` on the
box. -/
noncomputable def centered? (box : Fin n → RationalInterval) (expr : Verified.Expr (Fin n))
    (validity : CertificateRoute (∀ x, x ∈ boxDomain box → expr.ValidAt fun j ↦ x j)) :
    Option (EnclosureAttempt (ℝ^n) (boxDomain box) (fun x ↦ expr.eval fun j ↦ x j)) := do
  let partials ← PartialEnclosures.collect? (partial? endpoints config box expr)
    (wideCoordinates box)
  let center ← enclose? endpoints config (centerBox box) expr
  pure (centeredFormAttempt box expr validity partials center)

/-- The enclosure `a` rounded outward into the ends of the backend: its interval enclosed by the
backend as the interval of the variable of a box of dimension one. Every value that `a` encloses
lies in the result. `none` when the backend has no enclosure of it, as past the largest finite
number of a format. -/
noncomputable def round? {α : Type*} {s : Set α} {fn : α → ℝ} (a : EnclosureAttempt α s fn) :
    Option (EnclosureAttempt α s fn) :=
  (enclose? endpoints config (fun _ : Fin 1 ↦ a.interval) (.var 0)).map fun r ↦
    { interval := r.interval
      sound := fun x hx ↦ by
        simpa using r.sound (WithLp.toLp 2 fun _ ↦ fn x) fun _ ↦ a.memReal hx
      steps := a.steps }

/--
The box planner on the backend of `endpoints` at the settings `config`, with at most `fuel` nested
face reductions.

A level encloses `expr` on `box` with the backend (`enclose?`), and there is no result when that
fails. The level stops there when that enclosure passes the test `done`, which a caller sets to the
comparison with the bounds it states, so that a piece that needs no refinement costs one evaluation;
`fun _ ↦ false` always refines. When the derivative routes apply to the simplified expression
(`derivativeRoutesApply`) and the backend proves it valid on the box (`validOn?`), the level also
forms the face reduction (`faces?`), whose faces are planned with one less fuel, or, when no
coordinate has a derivative of one sign, the centered form (`centered?`, when
`centeredFormApplies`), intersects that enclosure with the natural one and rounds the result outward
into the backend (`round?`). The routes run on `Verified.Expr.simplify expr` and are transported
back by `transportSimplifiedAttempt`. A face fixes one coordinate, so fuel `n` reduces every
coordinate that the derivative signs allow.
-/
noncomputable def plan? (done : RationalInterval → Bool) :
    ℕ → (box : Fin n → RationalInterval) → (expr : Verified.Expr (Fin n)) →
      Option (EnclosureAttempt (ℝ^n) (boxDomain box) (fun x ↦ expr.eval fun j ↦ x j))
  | 0, box, expr => enclose? endpoints config box expr
  | fuel + 1, box, expr =>
    match enclose? endpoints config box expr with
    | none => none
    | some natural =>
      if done natural.interval then some natural else
      let simplified := Verified.Expr.simplify expr
      let refined : Option (EnclosureAttempt (ℝ^n) (boxDomain box)
          (fun x ↦ simplified.eval fun j ↦ x j)) :=
        if derivativeRoutesApply box simplified then do
          let validity ← validOn? endpoints config box simplified
          let faces :=
            faces? endpoints config box simplified (plan? done fuel · simplified) validity
          match faces with
          | some faces => some faces
          | none =>
            if centeredFormApplies box simplified then
              centered? endpoints config box simplified validity
            else none
        else none
      match refined with
      | none => some natural
      | some refined =>
        some ((round? endpoints config
          (natural.meet (transportSimplifiedAttempt box expr refined))).getD natural)

variable {endpoints config}

/-- **The planner has a result exactly when the natural evaluation has one**: the derivative
routes only sharpen an enclosure, so every failure of `plan?` is a failure of `enclose?`, which
`obstruction?` explains. -/
theorem plan?_isSome_iff {done : RationalInterval → Bool} {fuel : ℕ}
    {box : Fin n → RationalInterval} {expr : Verified.Expr (Fin n)} :
    (plan? endpoints config done fuel box expr).isSome = true ↔
      (enclose? endpoints config box expr).isSome = true := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    simp only [plan?]
    split
    · next h => simp [h]
    · next natural h =>
      simp only [h, Option.isSome_some, iff_true]
      split
      · rfl
      · split <;> rfl

/-- The interval of the rounding `round? a` of an enclosure is the reading as rationals of an
interval of the backend's ends. -/
theorem exists_decode_of_round? {α : Type*} {s : Set α} {fn : α → ℝ}
    {a b : EnclosureAttempt α s fn} (h : round? endpoints config a = some b) :
    ∃ I : Interval endpoints.Carrier,
      I.decode? (endpoints.base config).decode = some b.interval.toFloatLib := by
  unfold round? at h
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, I, -, -, hdecode⟩ := exists_of_enclose? hr
  exact ⟨I, hdecode⟩

/-- **The ends of a planned enclosure are ends of the backend.** The interval of a result of
`plan?` is the reading as rationals of an interval of the backend's ends: the natural enclosure,
or the rounding of the intersection of the routes (`round?`). For an IEEE format these ends are
finite numbers of the format (`CAS.CEGA.ends_of_encloseBoxFloat?`). -/
theorem exists_decode_of_plan? {done : RationalInterval → Bool} {fuel : ℕ}
    {box : Fin n → RationalInterval} {expr : Verified.Expr (Fin n)}
    {a : EnclosureAttempt (ℝ^n) (boxDomain box) (fun x ↦ expr.eval fun j ↦ x j)}
    (h : plan? endpoints config done fuel box expr = some a) :
    ∃ I : Interval endpoints.Carrier,
      I.decode? (endpoints.base config).decode = some a.interval.toFloatLib := by
  have natural : ∀ b, enclose? endpoints config box expr = some b →
      ∃ I : Interval endpoints.Carrier,
        I.decode? (endpoints.base config).decode = some b.interval.toFloatLib := fun b hb ↦ by
    obtain ⟨_, I, -, -, hdecode⟩ := exists_of_enclose? hb
    exact ⟨I, hdecode⟩
  cases fuel with
  | zero => exact natural a h
  | succ fuel =>
    simp only [plan?] at h
    split at h
    · cases h
    · next b hb =>
      split at h
      · obtain rfl := Option.some.inj h
        exact natural _ hb
      · split at h
        · obtain rfl := Option.some.inj h
          exact natural _ hb
        · obtain rfl := Option.some.inj h
          cases hround : round? endpoints config _ with
          | none => simpa [Option.getD, hround] using natural b hb
          | some c => simpa [Option.getD, hround] using exists_decode_of_round? hround

end CAS.CEGA.Check
