module

public import Lentil.Tactics.FiniteWindow

/-!
# Action formulas as the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ`

`Enabled f`, `𝒲ℱ f` and `𝒮ℱ f` take an action. This file lets `f` be a temporal formula that
reads only the current and the next state, an *action formula*, such as `⌜ g ⌝ ∧ (a ∨ b)` or
`⟨ a ⟩ ∧ ◯ ⌜ h ⌝`. The formula `f` stands for the action `action_of_pred f`.

- A single term atom keeps its reading. An action `a` gives `𝒲ℱ a` itself, with no
  `action_of_pred`. A temporal formula `p` gives `𝒲ℱ (action_of_pred p)`. Other types are rejected.
- In a formula with structure, each term atom whose type is `action σ` is read as `⟨ · ⟩`, so
  `𝒲ℱ (a ∨ b)` is `𝒲ℱ (⟨ a ⟩ ∨ ⟨ b ⟩)`. A term atom of type `pred σ` stays a formula.

`action_of_pred f` has the intended meaning only when `f` reads at most two states. This is
checked here with the `HasFiniteWindow` instances of `tfinite_window`: the window of `f` must be
at most two. So `◯ ◯ ⌜ g ⌝` is rejected because it reads three states, and `◇ ⟨ a ⟩` because it
has no finite window.

Lean terms are elaborated as actions through `action_from_term%` (see `Lentil.Basic`). A client
can register its own elaborator for that syntax to read some terms differently.
-/

public meta section

namespace Lentil

open Lean Elab Term Meta
open LentilLib (attemptTermElabM)

/-- Internal: a Lean term `t` in an action formula with structure, read as a formula: `⟨ t ⟩` when
`t` is an action, and `t` itself when it is a temporal formula. -/
syntax (name := actionFormulaFromTerm) "action_formula_from_term% " term:max : term

/-- Rewrites Lean terms used directly as formulas in `f` with `g`.

The traversal leaves nested `Enabled`, `𝒲ℱ` and `𝒮ℱ` to elaborate their own arguments. It also
stops at nodes whose kind is registered in the current `term` category, which covers ordinary
Lean terms such as binder types and `l` in `⋁ x ∈ l, f`. -/
partial def mapTlfmlTermAtoms [Monad m] [MonadEnv m] [MonadQuotation m]
    (g : Term → m (TSyntax `tlfml)) (f : TSyntax `tlfml) : m (TSyntax `tlfml) := do
  -- NOTE: `cat.kinds` records parser declaration names. A custom term parser can emit
  -- a different node kind, which can reach the recursive case below.
  let termKinds := match (Parser.parserExtension.getState (← getEnv)).categories.find? `term with
    | some cat => cat.kinds
    | none => {}
  return ⟨← go termKinds f⟩
where
  go (termKinds : Parser.SyntaxNodeKindSet) (stx : Syntax) : m Syntax := do
    -- a term atom, possibly in parentheses, which may take its `·`; see `tlfmlTermAtom?`
    if let some t ← tlfmlTermAtom? ⟨stx⟩ then return (← g t).raw
    match stx with
    | `(tlfml| Enabled $_) | `(tlfml| 𝒲ℱ $_) | `(tlfml| 𝒮ℱ $_) => return stx
    | _ =>
      let .node info kind args := stx | return stx
      if termKinds.contains kind then return stx
      -- Visit every child of an unrecognized node, including formulas that an extension
      -- stores as syntax data.
      return .node info kind (← args.mapM (go termKinds))

/-- A state type `σ`, with its universe `u`. -/
private structure StateType where
  u : Level
  σ : Expr

private def StateType.action (s : StateType) : Expr := mkApp (mkConst ``action [s.u]) s.σ
private def StateType.pred (s : StateType) : Expr := mkApp (mkConst ``pred [s.u]) s.σ

/-- A fresh state type, unified with the expected type if there is one: `action σ`, or `pred σ`
when `isPred` holds. -/
private def stateTypeFor (expectedType? : Option Expr) (isPred : Bool) : TermElabM StateType := do
  let u ← mkFreshLevelMVar
  let s : StateType := ⟨u, ← mkFreshExprMVar (mkSort (.succ u))⟩
  if let some expectedType := expectedType? then
    discard <| isDefEq expectedType (if isPred then s.pred else s.action)
  return s

/-- Elaborates the Lean term `t` as an action, through `action_from_term%`. -/
private def elabTermAsAction (t : Term) (s : StateType) : TermElabM (Except Exception Expr) := do
  attemptTermElabM <| elabTermEnsuringType (← `(action_from_term% $t)) s.action

/-- Reports a term atom `t` that is neither an action nor a temporal formula. When `t` elaborates
on its own, the error gives its type. Otherwise it is `exAction`, the error of reading `t` as an action. -/
private def throwAtomTypeError (t : Term) (exAction : Exception) : TermElabM α := do
  match ← attemptTermElabM (withSynthesize do instantiateMVars (← inferType (← elabTerm t none))) with
  | .ok type =>
    throwErrorAt t m!"the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` can only use atoms that are \
      actions (`Lentil.action σ`) or temporal formulas (`Lentil.pred σ`), but{indentD t}\n\
      has type{indentExpr type}"
  | .error _ => throw exAction

/-- Returns the reason `p` cannot be read as an action formula, or `none` for a window of at most
two states. Elaboration and printing use the same instance search and width check. -/
private def actionWindowError? (σ p : Expr) (u : Level) : MetaM (Option MessageData) := do
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let .some _ ← trySynthInstance (mkApp3 (mkConst ``HasFiniteWindow [u]) σ p n)
    | return some m!"Lean could not bound the states it reads: there is no \
        `Lentil.HasFiniteWindow` instance for it. `□`, `◇`, `𝑈` and `↝` read the whole future, \
        and a temporal formula given as a variable or a definition has no such instance."
  let n ← instantiateMVars n
  let some width ← (evalNat (← withTransparency .all <| whnf n)).run
    | return some m!"its window{indentExpr n}\ndoes not reduce to a numeral"
  unless width ≤ 2 do
    return some m!"reads {width} states"
  return none

/-- Checks that the formula `p`, written `f`, reads at most the current and the next state. -/
def checkActionWindow (f : Syntax) (σ p : Expr) (u : Level) : TermElabM Unit := do
  let p ← instantiateMVars p
  -- An error in `p` has been reported already.
  if p.hasSyntheticSorry then return
  if let some reason ← actionWindowError? σ p u then
    throwErrorAt f "the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` may read only the current and the \
      next state, but{indentD f}\n{reason}"

/-- Reads a Lean term `t` in an action formula with structure: `⟨ t ⟩` when `t` is an action, and
`t` itself when it is a temporal formula. -/
@[term_elab actionFormulaFromTerm] def elabActionFormulaFromTerm : TermElab := fun stx expectedType? => do
  let `(action_formula_from_term% $t) := stx | throwUnsupportedSyntax
  let s ← stateTypeFor expectedType? true
  match ← elabTermAsAction t s with
  | .ok a => return mkApp2 (mkConst ``action_pred [s.u]) s.σ a
  | .error exAction =>
    match ← attemptTermElabM (elabTermEnsuringType t s.pred) with
    | .ok p => return p
    | .error _ => throwAtomTypeError t exAction

/-- Reads the argument `f` of `Enabled f`, `𝒲ℱ f` or `𝒮ℱ f` as an action; see the module
docstring. This replaces `elabActionFromTlfmlOfTerm` of `Lentil.Basic`. -/
@[term_elab actionFromTlfml] def elabActionFromTlfml : TermElab := fun stx expectedType? => do
  let `(action_from_tlfml% $f) := stx | throwUnsupportedSyntax
  match ← tlfmlTermAtom? f with
  | some t =>
    let s ← stateTypeFor expectedType? false
    -- An action keeps its old reading, with no `action_of_pred`; a formula `p` becomes `action_of_pred p`.
    match ← elabTermAsAction t s with
    | .ok a => return a
    | .error exAction =>
      match ← attemptTermElabM (withSynthesize <| elabTermEnsuringType t s.pred) with
      | .ok p =>
        checkActionWindow f s.σ p s.u
        return mkApp2 (mkConst ``action_of_pred [s.u]) s.σ p
      | .error _ => throwAtomTypeError t exAction
  | none =>
    let s ← stateTypeFor expectedType? false
    -- Let the context determine the state type first, which helps atoms such as `fun s t => …`.
    tryPostponeIfMVar s.σ
    let f' ← mapTlfmlTermAtoms (fun t => do `(tlfml| $(← `(action_formula_from_term% $t)):term)) f
    let p ← withSynthesize <| elabTermEnsuringType (← `([tlfml| $f'])) s.pred
    checkActionWindow f s.σ p s.u
    return mkApp2 (mkConst ``action_of_pred [s.u]) s.σ p

open PrettyPrinter.Delaborator SubExpr in
/-- Prints a structured `action_of_pred p` argument as the formula accepted by the elaborator. -/
@[delab tlfml_action_formula_arg] def delabActionFormulaArg : Delab := do
  let_expr c@action_of_pred σ p := (← getExpr) | failure
  let [u] := c.constLevels! | failure
  -- Message printing may omit the local instances, including a certificate for an abstract `p`.
  let fits ← liftM (m := MetaM) <| withoutModifyingState do
    try
      withLocalInstances (← getLCtx).decls.toList.reduceOption do
        return (← actionWindowError? σ p u).isNone
    catch _ => return false  -- Instance search can exhaust its heartbeat budget.
  guard fits
  let f ← withAppArg delab_tlfml_inner
  match f with
  -- Keep `action_of_pred p` by letting the caller print the original action. Reading `𝒲ℱ p`
  -- back would require a finite-window instance for `p`.
  | `(tlfml| $_:term) => failure
  -- A formula atom such as `⌜g⌝` already forms a complete argument to `𝒲ℱ`.
  | `(tlfml| ⌜ $_ ⌝) | `(tlfml| ⌞ $_ ⌟) | `(tlfml| ⟨ $_ ⟩) | `(tlfml| ⊤) | `(tlfml| ⊥) =>
    `([tlfml| $f])
  -- Group compound formulas so `𝒲ℱ (⟨a⟩ ∨ ⟨b⟩)` takes the whole disjunction.
  | _ => `([tlfml| ($f)])

end Lentil

end
