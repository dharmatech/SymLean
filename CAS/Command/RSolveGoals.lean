/-
Copyright (c) 2026 SymLean Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SymLean Team
-/

module

public import CAS.Command.RSolve
public import CAS.Tactic.Syntax
public meta import CAS.Command.RSolve
public meta import CAS.Tactic.RouteRegistry

/-!
# Closed forms of recurrences in a proof

Bare `cas` proves `a t = Y` and `∀ n, a n = Y n` for a sequence `a : ℕ → ℝ` of the local
context when the hypotheses give a linear recurrence `∀ n, …` with constant rational
coefficients for `a` and its values at `d` consecutive indices, `d` the order of the recurrence:
the closed form follows from the theorem that `#cas [rsolve a n, a k₀ = v₀, …]` proves,
`LinearRecurrence.rec_ivp`, applied to these hypotheses. The route `route` is registered under
`rsolve`.

## Implementation notes

The route reads the recurrence and the initial values from the hypotheses as `rsolve` reads them
from the command: it prints each one (`PrettyPrinter.delab`), drops the coercion arrows, which
the parser of `#cas` does not read and the elaborator puts back, and hands the text to
`RSolve.readRecurrence`, `RSolve.readInitial` and `RSolve.ivpTheorem`. Their theorem
`∀ a, ((∀ n, eq) ∧ a k₀ = v₀ ∧ ⋯) ↔ ∀ n, a n = Y` is applied to the local sequence and its
hypotheses, so a hypothesis that does not denote the recurrence `rsolve` solved does not
typecheck there, and the route fails. The closed form `Y t` is identified with the right side of
the goal by `rfl`, `ring1` or `cas`. A recurrence whose characteristic polynomial has roots that
`rsolve` names only by enclosures is left to other routes, since a goal cannot state its closed
form without them.
-/

public meta section

namespace CAS.Command.RSolveGoals

open Lean Elab Tactic Meta

/-- The sequence `a : ℕ → ℝ`, a local variable, whose value `a t` is the left side of the
target `a t = rhs` or `∀ n : ℕ, a n = rhs`. -/
def sequence? (target : Expr) : MetaM (Option FVarId) := do
  let body := match target.consumeMData with
    | .forallE _ (.const ``Nat []) body _ => body
    | target => target
  let some (type, lhs, _) := body.consumeMData.eq? | return none
  unless type.isConstOf ``Real do return none
  let .app (.fvar a) _ := lhs.consumeMData | return none
  let aType ← whnfR (← inferType (.fvar a))
  unless aType.isArrow && aType.bindingDomain!.isConstOf ``Nat &&
      aType.bindingBody!.isConstOf ``Real do return none
  return some a

/-- The hypotheses `∀ n : ℕ, lhs = rhs` that mention the sequence `a`. -/
def recurrenceHypotheses (a : FVarId) : MetaM (Array LocalDecl) := do
  (← getLCtx).decls.toArray.filterMapM fun decl? ↦ do
    let some decl := decl? | return none
    if decl.isImplementationDetail then return none
    let type ← instantiateMVars decl.type
    let .forallE _ (.const ``Nat []) body _ := type.consumeMData | return none
    let some (_, _, _) := body.consumeMData.eq? | return none
    return if body.containsFVar a then some decl else none

/-- The goal predicate of `route`: the target is `a t = rhs` or `∀ n, a n = rhs` for a local
sequence `a : ℕ → ℝ` with a hypothesis `∀ n : ℕ, lhs = rhs` that mentions it. -/
def isRecurrenceGoal : Tactic.RouteRegistry.GoalPredicate := fun target ↦ do
  let some a ← sequence? target | return false
  return !(← recurrenceHypotheses a).isEmpty

/-- `stx` without the coercion arrows `↑x`. -/
partial def dropCoercions : Syntax → Syntax
  | .node info kind args =>
      if kind == ``coeNotation && args.size == 2 then dropCoercions args[1]!
      else .node info kind (args.map dropCoercions)
  | stx => stx

/-- `e` as term syntax, printed with Lean's default notation and without coercion arrows. -/
def termOf (e : Expr) : MetaM (TSyntax `term) := do
  let stx ← withOptions (fun o ↦ (o.setBool `pp.all false).setBool `pp.explicit false) <|
    PrettyPrinter.delab e
  return ⟨dropCoercions stx.raw⟩

/-- The name of the index of the recurrence: the name of its binder in the hypothesis, or `n`
for a binder without a name to write. Only the recurrence, where it shadows any local of the same
name, uses it. -/
def indexName (binder : Name) : Name :=
  if binder.isAtomic && !binder.hasMacroScopes && !binder.isAnonymous then binder else `n

/-- The initial values `a k = v` among the hypotheses, by index `k`: for each numeral `k`, the
first such hypothesis. -/
def initialHypotheses (a : FVarId) : MetaM (Array (Nat × LocalDecl × Expr)) := do
  let mut out : Array (Nat × LocalDecl × Expr) := #[]
  for decl in (← getLCtx) do
    if decl.isImplementationDetail then continue
    let some (_, lhs, rhs) := (← instantiateMVars decl.type).consumeMData.eq? | continue
    let .app (.fvar f) k := lhs.consumeMData | continue
    unless f == a do continue
    let some k := k.consumeMData.nat? | continue
    unless out.any (·.1 == k) do out := out.push (k, decl, rhs)
  return out

/-- The first index `k₀` with hypotheses for `k₀, …, k₀ + d - 1`, and those hypotheses. -/
def consecutive (values : Array (Nat × LocalDecl × Expr)) (d : Nat) :
    Option (Array (Nat × LocalDecl × Expr)) := do
  let sorted := values.qsort (·.1 < ·.1)
  let k₀ ← sorted.find? fun (k, _) ↦ (List.range d).all fun i ↦ sorted.any (·.1 == k + i)
  return (Array.range d).filterMap fun i ↦ sorted.find? (·.1 == k₀.1 + i)

/-- A proof of `∀ n, a n = Y n` from the recurrence `hrec` and the initial values of `a`, by the
theorem of `rsolve` with these values. -/
def closedFormProof (a : FVarId) (hrec : LocalDecl) : TacticM Expr := do
  let seq := (← a.getDecl).userName
  let .forallE binder _ body _ := (← instantiateMVars hrec.type).consumeMData
    | throwError "internal error"
  let index := indexName binder
  let equation ← withLocalDeclD index (mkConst ``Nat) fun n ↦ termOf (body.instantiate1 n)
  let problem ← Lean.liftCommandElabM <| RSolve.readRecurrence seq index equation
  unless Algebra.Dense.degree problem.roots.R = 0 do
    throwError "the characteristic polynomial of {hrec.userName} has roots that \
      `#cas [rsolve {seq} {index}]` names only by enclosures"
  let d := problem.recurrence.order
  let some initial := consecutive (← initialHypotheses a) d
    | throwError "{hrec.userName} has order {d}, and the hypotheses give no values \
        {seq} k, …, {seq} (k + {d - 1}) at {d} consecutive indices"
  let initialStx ← initial.mapM fun (k, _, v) ↦ do
    `($(mkIdent seq):ident $(Syntax.mkNumLit (toString k)):num = $(← termOf v))
  let (k₀, sorted) ← Lean.liftCommandElabM <|
    RSolve.readInitial equation seq d (initialStx.map (·.raw))
  let (_, proof) ← RSolve.ivpTheorem problem.recurrence problem.part problem.roots
    (mkIdent seq) (mkIdent index) equation k₀ (sorted.map (·.1.2)) (sorted.map (·.2))
  let premise ← initial.foldrM (init := none) fun (_, decl, _) acc? ↦ do
    match acc? with
    | none => return some decl.toExpr
    | some acc => return some (← mkAppM ``And.intro #[decl.toExpr, acc])
  let some premise := premise | throwError "internal error"
  mkAppM ``Iff.mp #[mkApp proof (.fvar a), ← mkAppM ``And.intro #[hrec.toExpr, premise]]

/-- The route of bare `cas` for closed forms of recurrences, registered under `rsolve`. -/
@[cas_route rsolve (priority := 1250) (goal := isRecurrenceGoal)]
def route : Tactic.RouteRegistry.Closer := fun _ ↦ do
  if (← whnfR (← getMainTarget)).isForall then
    let (_, goal) ← (← getMainGoal).intro1
    replaceMainGoal [goal]
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let some a ← sequence? target | throwError "cas rsolve route: expected a t = rhs"
    let some (_, lhs, rhs) := target.consumeMData.eq?
      | throwError "cas rsolve route: internal error"
    let mut failures : Array MessageData := #[]
    for hrec in ← recurrenceHypotheses a do
      let saved ← saveState
      try
        let key ← closedFormProof a hrec
        let fact := mkApp key lhs.consumeMData.appArg!
        let some (_, _, value) := (← inferType fact).eq? | throwError "internal error"
        let gap ← mkFreshExprSyntheticOpaqueMVar (← mkEq value rhs)
        (← getMainGoal).assign (← mkEqTrans fact gap)
        replaceMainGoal [gap.mvarId!]
        try
          evalTactic (← `(tactic| first | rfl | ring1 | cas))
        catch _ =>
          throwError "the closed form {value} of the recurrence {hrec.userName} is not \
            identified with {rhs}"
        unless (← getUnsolvedGoals).isEmpty do throwError "goals remain"
        return { replay := ← `(tactic| cas), finalAttribution? := some ``LinearRecurrence.rec_ivp }
      catch error =>
        saved.restore
        failures := failures.push error.toMessageData
    throwError "cas rsolve route: {MessageData.joinSep failures.toList "; "}"

end CAS.Command.RSolveGoals
