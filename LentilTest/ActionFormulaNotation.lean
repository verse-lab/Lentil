import Lentil

/- Tests for action formulas as the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ`
   (`Lentil.Elab.ActionFormula`). -/

namespace Lentil.Test.ActionFormulaNotation

open Lentil

variable {σ : Type u} (g h : σ → Prop) (a b : action σ) (c : Nat → action σ) (p : pred σ)
  (A : Nat → action σ) (n : Nat)

/-! ## A single action keeps its reading -/

example : True := by
  guard_expr [tlfml| 𝒲ℱ a] =ₛ weak_fairness a
  guard_expr [tlfml| 𝒮ℱ (A n)] =ₛ strong_fairness (A n)
  guard_expr [tlfml| Enabled ((a))] =ₛ tl_enabled a
  guard_expr [tlfml| Enabled A n ∧ p] =ₛ tl_and (tl_enabled (A n)) p
  trivial

example : [tlfml| 𝒲ℱ (fun s t => a s t ∨ b s t)] = weak_fairness (fun s t => a s t ∨ b s t) := rfl
-- binder types that only the expected type `action σ` gives
example : pred (Nat × Nat) := [tlfml| 𝒲ℱ (fun s t => s.1 = t.1)]
-- A lambda that also fits `pred σ` is read as an action, alone and inside a connective.
example : True := by
  guard_expr ([tlfml| 𝒲ℱ (fun _ _ => True)] : pred σ) =ₛ weak_fairness (fun _ _ => True)
  guard_expr [tlfml| Enabled ((fun _ _ => True) ∧ a)] =ₛ
    tl_enabled (action_of_pred (tl_and (action_pred (fun _ _ => True)) (action_pred a)))
  trivial

-- parentheses around an atom take its `·`, as they did when the argument was a term
example (hop : σ → Nat → σ → Prop) : [tlfml| Enabled (hop · 1)] = tl_enabled (fun s => hop s 1) :=
  rfl
example (hop : σ → Nat → σ → Prop) : [tlfml| Enabled ((hop · 1))] = tl_enabled (fun s => hop s 1) :=
  rfl

-- As with Lean's parentheses, parentheses that a macro makes do not take a `·` that the caller
-- writes. Parentheses that the caller writes still do.
local macro "wrap_enabled " t:term:lead : term => `([tlfml| Enabled ($t:term)])
example (hop : σ → Nat → σ → Prop) : wrap_enabled (hop · 1) = tl_enabled (fun s => hop s 1) := rfl
/-- error: invalid occurrence of `·` notation, it must be surrounded by parentheses (e.g. `(· + 1)`) -/
#guard_msgs in
example (hop : σ → Nat → σ → Prop) : pred σ := wrap_enabled hop · 1

/-! ## Action formulas

An argument with structure is the action `action_of_pred f`, where each atom of type `action σ`
is read as `⟨ · ⟩`. -/

example : [tlfml| 𝒲ℱ (a ∨ b)] = weak_fairness (action_of_pred [tlfml| ⟨a⟩ ∨ ⟨b⟩]) := rfl
example : [tlfml| Enabled (⌜g⌝ ∧ a)] = tl_enabled (action_of_pred [tlfml| ⌜g⌝ ∧ ⟨a⟩]) := rfl
example : [tlfml| 𝒲ℱ (⟨a⟩ ∧ ◯ ⌜g⌝)] = weak_fairness (action_of_pred [tlfml| ⟨a⟩ ∧ ◯ ⌜g⌝]) := rfl
example : [tlfml| 𝒲ℱ (∃ n, c n)] = weak_fairness (action_of_pred [tlfml| ∃ n, ⟨c n⟩]) := rfl
example : [tlfml| 𝒲ℱ (∃ n < 3, c n)] =
    weak_fairness (action_of_pred [tlfml| ∃ n, ⌞ n < 3 ⌟ ∧ ⟨c n⟩]) := rfl
example : [tlfml| 𝒮ℱ (a ∨ ⌜g⌝ ∧ ◯ ⌜h⌝)] =
    strong_fairness (action_of_pred [tlfml| ⟨a⟩ ∨ ⌜g⌝ ∧ ◯ ⌜h⌝]) := rfl
example (xs : List Nat) : [tlfml| 𝒲ℱ (∃ x ∈ xs, c x)] =
    weak_fairness (action_of_pred [tlfml| ∃ x, ⌞ x ∈ xs ⌟ ∧ ⟨c x⟩]) := rfl
-- parentheses around an atom take its `·` here too
example (hop : σ → Nat → σ → Prop) : [tlfml| 𝒲ℱ ((hop · 1) ∨ a)] =
    weak_fairness (action_of_pred [tlfml| ⟨fun s => hop s 1⟩ ∨ ⟨a⟩]) := rfl
example (hop : σ → Nat → σ → Prop) : [tlfml| 𝒲ℱ (((hop · 1)) ∨ a)] =
    weak_fairness (action_of_pred [tlfml| ⟨fun s => hop s 1⟩ ∨ ⟨a⟩]) := rfl

-- the formula is kept as it is written
example : True := by
  guard_expr [tlfml| 𝒲ℱ (a ∨ b)] =ₛ
    weak_fairness (action_of_pred (tl_or (action_pred a) (action_pred b)))
  trivial

-- an atom of type `pred σ` stays a formula, and alone it becomes `action_of_pred`
example : [tlfml| 𝒮ℱ (a ∨ state_pred g)] = strong_fairness (action_of_pred [tlfml| ⟨a⟩ ∨ ⌜g⌝]) :=
  rfl
example : [tlfml| 𝒮ℱ (state_pred g)] = strong_fairness (action_of_pred (state_pred g)) := rfl
example : [tlfml| 𝒲ℱ ◯ ⌜g⌝] = weak_fairness (action_of_pred [tlfml| ◯ ⌜g⌝]) := rfl

-- A local two-state certificate admits an abstract predicate in either position.
example [HasFiniteWindow p 2] : True := by
  guard_expr [tlfml| Enabled p] =ₛ tl_enabled (action_of_pred p)
  guard_expr [tlfml| 𝒮ℱ (a ∨ p)] =ₛ strong_fairness (action_of_pred (tl_or (action_pred a) p))
  trivial

-- a nested `Enabled` reads its own argument
example : [tlfml| Enabled (Enabled (a ∨ b) ∧ a)] =
    tl_enabled (action_of_pred [tlfml| Enabled (a ∨ b) ∧ ⟨a⟩]) := rfl

-- A formula inside a Lean term of the argument, such as the bound of `∃ n < _` or the list of `⋁`,
-- is a formula of its own: its atoms are not read as actions.
section
variable (size : pred σ → Nat) (indices : pred σ → List Nat)
example : True := by
  guard_expr [tlfml| 𝒲ℱ (∃ n < size [tlfml| fun _ _ => True], c n)] =ₛ
    weak_fairness (action_of_pred [tlfml| ∃ n, ⌞ n < size (fun _ _ => True) ⌟ ∧ ⟨c n⟩])
  trivial
/--
error: Application type mismatch: The argument
  a
has type
  action σ
but is expected to have type
  pred σ
in the application
  indices a
-/
#guard_msgs in
example := [tlfml| 𝒲ℱ (⋁ x ∈ indices [tlfml| a], c x)]
end

-- binder types that only the expected type `pred σ` of an atom gives
example : pred (Nat × Nat) := [tlfml| 𝒲ℱ ((fun s t => s.1 = t.1) ∨ ⌜fun s => s.2 = 0⌝)]

-- in sequents
example : (𝒲ℱ (a ∨ b) ∧ Enabled (⌜g⌝ ∧ a)) |-tl- (Enabled (⌜g⌝ ∧ a)) := by
  tstart hwf h
  tassumption

/-! ## Errors -/

/--
error: the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` may read only the current and the next state, but
  (◯◯⌜ g ⌝)
reads 3 states
-/
#guard_msgs in
example := [tlfml| 𝒲ℱ (◯ ◯ ⌜g⌝)]

/--
error: the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` may read only the current and the next state, but
  (◇⟨ a ⟩)
Lean could not bound the states it reads: there is no `Lentil.HasFiniteWindow` instance for it. `□`, `◇`, `𝑈` and `↝` read the whole future, and a temporal formula given as a variable or a definition has no such instance.
-/
#guard_msgs in
example := [tlfml| 𝒲ℱ (◇ ⟨a⟩)]

/--
error: the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` may read only the current and the next state, but
  p
Lean could not bound the states it reads: there is no `Lentil.HasFiniteWindow` instance for it. `□`, `◇`, `𝑈` and `↝` read the whole future, and a temporal formula given as a variable or a definition has no such instance.
-/
#guard_msgs in
example := [tlfml| Enabled p]

/--
error: the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` may read only the current and the next state, but
  p
its window
  w
does not reduce to a numeral
-/
#guard_msgs in
example (w : Nat) [HasFiniteWindow p w] := [tlfml| Enabled p]

/--
error: the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` can only use atoms that are actions (`Lentil.action σ`) or temporal formulas (`Lentil.pred σ`), but
  (5 : Nat)
has type
  Nat
-/
#guard_msgs in
example := [tlfml| 𝒲ℱ (5 : Nat)]

/--
error: the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` can only use atoms that are actions (`Lentil.action σ`) or temporal formulas (`Lentil.pred σ`), but
  n
has type
  Nat
-/
#guard_msgs in
example := [tlfml| 𝒲ℱ (a ∨ n)]

-- an error in an atom is reported as it is
/-- error: Unknown identifier `foo` -/
#guard_msgs in
example : pred σ := [tlfml| 𝒲ℱ (fun s t => foo s t)]

/-! ## Printing

`action_of_pred f` is printed as `f` when `f` has structure and passes the window check.
The printed form reads back as the same term. -/

/-- info: [tlfml|𝒲ℱ (⟨ a ⟩ ∨ ⟨ b ⟩)] : pred σ -/
#guard_msgs in #check [tlfml| 𝒲ℱ (a ∨ b)]

/-- info: [tlfml|Enabled (⌜ g ⌝ ∧ ⟨ a ⟩) → 𝒮ℱ (⟨ a ⟩ ∧ ◯⌜ h ⌝)] : pred σ -/
#guard_msgs in #check [tlfml| Enabled (⌜g⌝ ∧ a) → 𝒮ℱ (a ∧ ◯ ⌜h⌝)]

/-- info: [tlfml|𝒲ℱ (∃ n, ⟨ c n ⟩) ∧ p] : pred σ -/
#guard_msgs in #check [tlfml| 𝒲ℱ (∃ n, c n) ∧ p]

/-- info: [tlfml|𝒲ℱ ⌜ g ⌝ ∧ 𝒲ℱ a ∧ Enabled A n] : pred σ -/
#guard_msgs in #check [tlfml| 𝒲ℱ ⌜g⌝ ∧ 𝒲ℱ a ∧ Enabled A n]

-- a plain formula keeps `action_of_pred`, as `Enabled p` would check the window of `p`
/-- info: [tlfml|Enabled action_of_pred p] : pred σ -/
#guard_msgs in #check tl_enabled (action_of_pred p)

-- The same compound formula gets the short form only with a usable window instance.
/-- info: [tlfml|Enabled action_of_pred [tlfml|p ∨ ⟨ a ⟩]] : pred σ -/
#guard_msgs in #check tl_enabled (action_of_pred [tlfml| p ∨ ⟨a⟩])

section
variable [HasFiniteWindow p 2]
/-- info: [tlfml|Enabled (p ∨ ⟨ a ⟩)] : pred σ -/
#guard_msgs in #check tl_enabled (action_of_pred [tlfml| p ∨ ⟨a⟩])
end

example : True := by
  guard_expr [tlfml| 𝒲ℱ (⟨ a ⟩ ∨ ⟨ b ⟩)] =ₛ [tlfml| 𝒲ℱ (a ∨ b)]
  guard_expr [tlfml| Enabled (⌜ g ⌝ ∧ ⟨ a ⟩) → 𝒮ℱ (⟨ a ⟩ ∧ ◯⌜ h ⌝)] =ₛ
    [tlfml| Enabled (⌜g⌝ ∧ a) → 𝒮ℱ (a ∧ ◯ ⌜h⌝)]
  guard_expr [tlfml| 𝒲ℱ (∃ n, ⟨ c n ⟩) ∧ p] =ₛ [tlfml| 𝒲ℱ (∃ n, c n) ∧ p]
  guard_expr [tlfml| 𝒲ℱ ⌜ g ⌝] =ₛ [tlfml| 𝒲ℱ ⌜g⌝]
  guard_expr [tlfml| Enabled action_of_pred p] =ₛ tl_enabled (action_of_pred p)
  trivial

open Lean Elab Tactic in
local elab "guard_pp_roundtrip " t:term : tactic => withMainContext do
  let original ← elabTerm t none
  let printed := (← PrettyPrinter.ppExpr original).pretty
  let parsed ← ofExcept (Parser.runParserCategory (← getEnv) `term printed)
  let result ← withoutRecover <| elabTermEnsuringType parsed (← Meta.inferType original)
  unless ← Meta.isDefEq original result do
    throwError "reading back {printed} changed the expression"

example : True := by
  guard_pp_roundtrip [tlfml| 𝒲ℱ (∃ n, c n) → Enabled (a ∧ ◯ ⌜g⌝)]
  guard_pp_roundtrip (tl_enabled (action_of_pred p))
  guard_pp_roundtrip (tl_enabled (action_of_pred [tlfml| ◯ ◯ ⌜g⌝]))
  -- inside a larger formula too
  guard_pp_roundtrip [tlfml| p ∧ Enabled action_of_pred [tlfml| ◯ ◯ ⌜g⌝]]
  guard_pp_roundtrip (tl_enabled (action_of_pred [tlfml| p ∨ ⟨a⟩]))
  trivial

example [HasFiniteWindow p 2] : True := by
  guard_pp_roundtrip (tl_enabled (action_of_pred [tlfml| p ∨ ⟨a⟩]))
  trivial

example (w : Nat) [HasFiniteWindow p w] : True := by
  guard_pp_roundtrip (tl_enabled (action_of_pred [tlfml| p ∨ ⟨a⟩]))
  trivial

set_option synthInstance.maxHeartbeats 1 in
example : True := by
  guard_pp_roundtrip (tl_enabled (action_of_pred [tlfml| ⟨a⟩ ∨ (⟨b⟩ ∧ ◯ ⌜g⌝)]))
  trivial

/--
trace: σ : Type u
g h : σ → Prop
a b : action σ
c : Nat → action σ
p : pred σ
A : Nat → action σ
n : Nat
hg : (𝒲ℱ (⟨ a ⟩ ∨ ⟨ b ⟩)) |-tl- (Enabled (⌜ g ⌝ ∧ ⟨ a ⟩))
⊢ ⏎
  h : 𝒲ℱ (⟨ a ⟩ ∨ ⟨ b ⟩)
  |-tl- Enabled (⌜ g ⌝ ∧ ⟨ a ⟩)
-/
#guard_msgs in
example (hg : (𝒲ℱ (a ∨ b)) |-tl- (Enabled (⌜g⌝ ∧ a))) : (𝒲ℱ (a ∨ b)) |-tl- (Enabled (⌜g⌝ ∧ a)) := by
  tstart h
  trace_state
  exact hg

/-! ## Reading terms differently

A client can read some Lean terms of the argument itself, as Veil does for the actions of a module,
with an elaborator of its own for `action_from_term%`. -/

/-- The action that the term `special` stands for. -/
def special_action : action Nat := fun s s' => s' = s + 1

open Lean Elab Term in
private partial def stripParens : Term → Term
  | `(($t)) => stripParens t
  | t => t

open Lean Elab Term in
/-- Reads the term `special` as `special_action`, and defers to the default otherwise. -/
@[term_elab Lentil.actionFromTerm] def elabSpecialTerm : TermElab := fun stx expectedType? => do
  let `(action_from_term% $t) := stx | throwUnsupportedSyntax
  let `(special) := stripParens t | throwUnsupportedSyntax
  elabTerm (mkIdent ``special_action) expectedType?

section
variable (b : action Nat) (g : Nat → Prop)

example : [tlfml| 𝒲ℱ special] = weak_fairness special_action := rfl
example : [tlfml| 𝒲ℱ (special)] = weak_fairness special_action := rfl
example : [tlfml| 𝒲ℱ (special ∨ b)] =
    weak_fairness (action_of_pred [tlfml| ⟨special_action⟩ ∨ ⟨b⟩]) := rfl
example : [tlfml| Enabled (⌜g⌝ ∧ (special))] =
    tl_enabled (action_of_pred [tlfml| ⌜g⌝ ∧ ⟨special_action⟩]) := rfl
example : [tlfml| 𝒲ℱ b] = weak_fairness b := rfl
end

end Lentil.Test.ActionFormulaNotation
