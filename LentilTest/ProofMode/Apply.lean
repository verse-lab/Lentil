import Lentil

/- Tests for the `tapply` tactic. -/

namespace Lentil.ProofMode.Test.Apply

open Lentil Lentil.ProofMode

variable {σ : Type u} (p q r : pred σ)

-- Backward apply of a `q |-tl- r` lemma reduces the goal to producing `q`.
example (lem : (q) |-tl- (r)) (h : (p) |-tl- (q)) : (p) |-tl- (r) := by
  tstart hp
  tapply lem
  guard_target =ₛ Entails [⟨"hp", p⟩] q
  exact h

-- Direct application also accepts a valid implication theorem.
example (lem : |-tl- (p → q)) : (p) |-tl- (q) := by
  tstart hp
  tapply lem
  guard_target =ₛ Entails [⟨"hp", p⟩] p
  exact pred_implies_refl _

-- Mixed application: a proof-mode hypothesis can be supplied as an argument.
example (lem : (p) |-tl- (q)) : (p) |-tl- (q) := by
  tstart hp
  -- tapply lem hp
  thave := lem hp
  tapply this

-- Lean arguments before the temporal theorem shape are consumed before
-- residual temporal premises become subgoals.
example (lem : ∀ _ : Nat, (p) |-tl- (q)) : (p) |-tl- (q) := by
  tstart hp
  tapply lem 0
  guard_target =ₛ Entails [⟨"hp", p⟩] p
  exact pred_implies_refl _

-- Once a Lean argument has exposed the theorem, temporal arguments are handled
-- by `tspecialize`.
example (lem : ∀ _ : Nat, (p) |-tl- (q)) : (p) |-tl- (q) := by
  tstart hp
  tapply lem (0 + 1) hp

-- Valid implication chains accept multiple proof-mode arguments.
example (lem : |-tl- (p → q → r)) : (p ∧ q) |-tl- (r) := by
  tstart hp hq
  tapply lem hp hq

-- Supplying only part of a chain leaves the residual premise as a proof-mode subgoal.
example (lem : |-tl- (p → q → s → r)) : (p ∧ q ∧ s) |-tl- (r) := by
  tstart hp hq hs
  tapply lem hp
  guard_target =ₛ Entails [⟨"hp", p⟩, ⟨"hq", q⟩, ⟨"hs", s⟩] [tlfml| q ∧ s]
  tsplit_ands <;> tassumption

-- Tuple arguments are flattened into the selected temporal premises.
example (lem : (p ∧ q) |-tl- (r)) : (p ∧ q) |-tl- (r) := by
  tstart hp hq
  tapply lem ⟨hp, hq⟩

-- The restricted prime form accepts formula syntax as theorem arguments.
example (lem : ∀ p : pred σ, (p) |-tl- (r)) : (p ∧ q) |-tl- (r) := by
  tstart hp hq
  tapply' lem (p ∧ q)
  guard_target =ₛ Entails [⟨"hp", p⟩, ⟨"hq", q⟩] [tlfml| p ∧ q]
  tsplit_ands <;> tassumption

-- Lean arguments before the theorem shape are consumed before temporal arguments.
example (lem : ∀ _ : Nat, (p) |-tl- (q)) : (p) |-tl- (q) := by
  tstart hp
  tapply' lem (0 + 1) hp

-- Valid implication chains specialize through proof-mode hypotheses.
example (lem : |-tl- (p → q → r)) : (p ∧ q) |-tl- (r) := by
  tstart hp hq
  tapply' lem hp hq

-- Formula arguments and tuple temporal arguments can appear in the same application.
example (lem : ∀ p : pred σ, (p) |-tl- (r)) : (p ∧ q) |-tl- (r) := by
  tstart hp hq
  tapply' lem (p ∧ q) ⟨hp, hq⟩

-- Explicit and implicit predicate parameters can appear in the same theorem.
example (lem : ∀ {p : pred σ} (q : pred σ), (p) |-tl- (q → p)) :
    (p) |-tl- ((q ∧ s) → p) := by
  tstart hp
  tapply' lem (q ∧ s) hp

-- The `@` form exposes implicit theorem arguments to positional arguments.
example (lem : ∀ {p : pred σ} (q : pred σ), (p) |-tl- (q → p)) :
    (p) |-tl- ((q ∧ s) → p) := by
  tstart hp
  tapply' @lem p (q ∧ s) hp

-- The head being applied can itself be a proof-mode temporal hypothesis.
example : ([tlfml| (p → q) ∧ p]) |-tl- (q) := by
  tstart h hp
  tapply h hp

-- Bare identifiers in the Lean local context win over temporal hypotheses.
example {P : Prop} (hpure : P) (lem : |-tl- (⌞ P ⌟ → q)) : (p) |-tl- (q) := by
  tstart hp
  tapply lem hpure

example (lem1 : |-tl- (a ∨ b)) (lem2 : |-tl- (a → c)) :
  (b → c) |-tl- (c) := by
  tstart hbc
  tapply Lentil.or_elim
  tsplit_ands
  · tapply lem1
  · tapply lem2
  · tassumption

-- Backward application of an introduction rule leaves both directions of a
-- biconditional as one conjunctive goal.
example (introRule : ∀ {a b : pred σ}, |-tl- ((a → b) → (b → a) → (a ↔ b))) :
    (p ∧ q) |-tl- (p ↔ q) := by
  tstart hp hq
  tapply introRule
  guard_target =ₛ Entails [⟨"hp", p⟩, ⟨"hq", q⟩] [tlfml| (p → q) ∧ (q → p)]
  tsplit_ands <;> (tintro h ; tassumption)

-- Apply the reverse implication of a biconditional hypothesis.
example (rev : ∀ {a b : pred σ}, |-tl- ((a ↔ b) → b → a)) : ((p ↔ q) ∧ q) |-tl- (p) := by
  tstart h hq
  tapply rev h hq

example (trans : ∀ {a b c : pred σ}, |-tl- ((a ↔ b) → (b ↔ c) → (a ↔ c)))
    (symm : ∀ {a b : pred σ}, |-tl- ((a ↔ b) → (b ↔ a))) :
    ((p ↔ q) ∧ (q ↔ r)) |-tl- (r ↔ p) := by
  tstart hpq hqr
  thave hpr := trans hpq hqr
  tapply symm hpr

example (refl : ∀ {a : pred σ}, |-tl- (a ↔ a)) : (r) |-tl- (p ↔ p) := by
  tstart hr
  tapply refl

-- Predicate parameters of inference rules are inferred from the target and
-- the temporal premises created by backward application.
example (rule : ∀ {a b : pred σ}, (a ∧ (a → b)) |-tl- (b)) : (p ∧ (p → q)) |-tl- (q) := by
  tstart ha hab
  tapply rule
  tsplit_ands <;> tassumption

section

variable (a b : pred σ)
variable (rule : ∀ {τ : Type u} {p q : pred τ} (next a : action τ),
    ((⟨next⟩ ∧ ⟨a⟩) ∧ (p ↝ q)) |-tl- (p ↝ q))
include rule

-- Applying an action rule with its action arguments supplied should still infer the
-- state predicates from the current goal.
example (next act : action σ) : (⊥) |-tl- (p ↝ q) := by
  tstart h
  tapply rule (next := next) (a := act)
  tcontradiction

example : (⊥) |-tl- (a ↝ b) := by
  tstart h
  tapply (rule _ _)
  on_goal 2=> exact fun _ _ => False
  on_goal 2=> exact fun _ _ => False
  tcontradiction

-- The prime form infers the formula parameters from the target and may omit
-- the explicit action arguments by inserting ordinary Lean holes.
example : (⊥) |-tl- (a ↝ b) := by
  tstart h
  tapply' rule
  on_goal 2=> exact fun _ _ => False
  on_goal 2=> exact fun _ _ => False
  tcontradiction

-- With `@`, implicit arguments such as the state type are supplied positionally.
example : (⊥) |-tl- (a ↝ b) := by
  tstart h
  tapply' @rule _ a b
  on_goal 2=> exact fun _ _ => False
  on_goal 2=> exact fun _ _ => False
  tcontradiction

end

section UnificationTest

private def inferenceMarker {α : Type v} {β : Type u} (x : α) : pred (α × β) :=
  fun e i => (e i).1 = x

private def inferenceSample {α : Type v} {β : Type u}
    (family : α → pred (α × β)) : pred (α × β) :=
  fun e i => family (e i).1 e i

private opaque inferenceWrap {γ : Type w} : pred γ → pred γ := fun formula => formula

-- The predicate family and point are constrained by reflected temporal
-- arguments. They must remain assignable until those arguments are inspected.
example {α : Type v} {β : Type u} (x : α)
    (rule : ∀ {family : α → pred (α × β)} {y : α},
      (inferenceMarker y ∧ inferenceSample family) |-tl- (family y)) :
    letI formula : pred (α × β) :=
      [tlfml|
        inferenceMarker x →
        inferenceSample (fun y => inferenceWrap (inferenceMarker y)) →
        inferenceWrap (inferenceMarker x)
      ]
    |-tl- (formula) := by
  tnormalize
  tstart hx hp
  tapply (rule) ⟨hx, hp⟩

-- Parameters are still inferred when some temporal premises remain as
-- backward-application goals.
example {α : Type v} {β : Type u} (x : α) (r : pred (α × β))
    (rule : ∀ {family : α → pred (α × β)} {y : α} {premise : pred (α × β)},
      (inferenceMarker y ∧ inferenceSample family) |-tl- (premise → family y)) :
    letI formula : pred (α × β) :=
      [tlfml|
        inferenceMarker x →
        inferenceSample (fun y => inferenceWrap (inferenceMarker y)) →
        r →
        inferenceWrap (inferenceMarker x)
      ]
    |-tl- (formula) := by
  tnormalize
  tstart hx hp hr
  tapply (rule (premise := r)) ⟨hx, hp⟩
  tassumption

-- An implicit parameter appearing only in the conclusion remains assignable
-- until backward application compares it with the current target. An ordinary
-- Lean argument may precede the reflected temporal argument.
example (rule : ∀ _ : Nat, ∀ {result : pred σ}, (p) |-tl- (result)) :
    (p) |-tl- (q) := by
  tstart hp
  tapply rule 0 hp

end UnificationTest

end Lentil.ProofMode.Test.Apply
