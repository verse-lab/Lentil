module

public import Lean

public meta section

open Lean Meta Elab Tactic

namespace LentilLib

/-- Add a single theorem to the environment by providing its name, type and proof. -/
def simpleAddTheorem (name : Name) (lvlParams : List Name) (type value : Expr) (nonComputable? : Bool) : CoreM Unit := do
  let thm := Declaration.thmDecl <| mkTheoremValEx name lvlParams type value []
  if nonComputable? then
    addDecl <| thm
    setEnv <| addNoncomputable (← getEnv) name
  else
    addAndCompile thm

/-- Prove a theorem at the level of `MetaM`, without going into the proof mode.

The proof is elaborated the way Lean elaborates the body of a `theorem`: under the
theorem's own name and universe names, and outside the exporting scope of a module,
since a theorem's proof is never exported. -/
def simpleProveTheorem (name : Name) (lvlParams : List Name) (type : Expr) (proofScript : TSyntax `term)
    (nonComputable? : Bool) : MetaM Unit := do
  let proof ← liftCommandElabM <| Command.liftTermElabM <|
      Term.withDeclName name <| Term.withLevelNames lvlParams <| withoutExporting do
    -- when things go wrong, print the proof goal
    let proof ← Term.elabTermAndSynthesize proofScript type
    if proof.hasSorry then
      trace[lentil.debug] "theorem {name} : {type} := {proofScript}"
    -- it is **SUPER WEIRD** that without adding this check, `proof` would still contain
    -- level metavariables, and `instantiateMVars` would not work as expected!
    check proof
    instantiateMVars proof
  simpleAddTheorem name lvlParams type proof nonComputable?

-- NOTE: `_root_.observing` captures exceptions without restoring state. The default rollback
-- used by `commitIfNoEx` keeps the failed attempt's info tree. `Term.observing` rolls back even
-- on success, returns a saved state for explicit commit, and rethrows internal exceptions
-- such as postponement.
/-- Runs `x` with error-to-`sorry` recovery disabled. Keeps its state changes on success, and
restores the previous state, including the info tree, before returning a caught exception. -/
def attemptTermElabM (x : Term.TermElabM α) : Term.TermElabM (Except Exception α) := do
  let saved ← saveState
  try
    return .ok (← Term.withoutErrToSorry x)
  catch ex =>
    saved.restore (restoreInfo := true)
    return .error ex

-- inspired by [this discussion](https://leanprover.zulipchat.com/#narrow/channel/239415-metaprogramming-.2F-tactics/topic/Generating.20fresh.20names.20for.20universe.20levels)
/-- Gives a name based on `baseName` that's not already in the list. -/
partial def mkUnusedName (names : List Name) (baseName : Name) : Name :=
  if not (names.contains baseName) then
    baseName
  else
    let rec loop (i : Nat := 0) : Name :=
      let w := Name.appendIndexAfter baseName i
      if names.contains w then
        loop (i + 1)
      else
        w
    loop 1

/-- Is `stx`, a `Term`, an `Ident`? -/
def termIdent? (stx : TSyntax `term) : TacticM (Option (TSyntax `ident)) := do
  match stx with
  | `(term| $id:ident) => pure (some id)
  | _ => pure none

-- NOTE: This comes from Mathlib
/-- Add the hypothesis `h : t`, given `v : t`, and return the new `FVarId`. -/
def «let» (g : MVarId) (h : Name) (v : Expr) (t : Option Expr := none) :
    MetaM (FVarId × MVarId) := do
  (← g.define h (← t.getDM (inferType v)) v).intro1P

/-- `delta_with% [defs] t` elaborates `t` and unfolds the listed definitions. -/
scoped syntax (name := deltaWith) "delta_with% " "[" ident,* "] " term : term

@[term_elab deltaWith] def elabDeltaWith : Term.TermElab
  | `(delta_with% [$defs:ident,*] $ty), expectedType? => do
    let names ← defs.getElems.mapM fun id => do
      return ← realizeGlobalConstNoOverloadWithInfo id
    let e ← Term.elabTerm ty expectedType?
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    deltaExpand e names.contains
  | _, _ => throwUnsupportedSyntax

/-- Declare an instance of `ty` from an instance of `ty` with the listed definitions unfolded. -/
-- NOTE: Lean attaches declaration hover info to the `declId` node. Parse and splice
-- that node unchanged to retain its original source range; splicing an `ident`
-- instead would create a synthetic `declId` wrapper without that original range.
scoped syntax "forward_instance " Lean.Parser.Command.declId " unfolding " "[" ident,* "]"
  bracketedBinder* " : " term : command

macro_rules
  | `(forward_instance $name:declId unfolding [$defs:ident,*] $binders:bracketedBinder* : $ty:term) =>
    `(instance $name:declId $binders:bracketedBinder*
        [h : delta_with% [$defs:ident,*] $ty] : $ty := h)

end LentilLib
