import Lentil

/- Tests for the proof-mode use of the leads-to rules in `Lentil/Rules/LeadsTo.lean`, and of the
curried fairness rules `wf1_original'` and `sf1_original'`. -/

namespace Lentil.Test.LeadsTo

open Lentil Lentil.ProofMode

variable {σ : Type u} (p q r s c : pred σ)

/-! ### `∃` and `∨` on the left -/

-- On the goal, `trewrite [← leads_to_exists_lhs]` turns `(∃ x, f x) ↝ q` into `∀ x, f x ↝ q`.
example {α : Type} (f : α → pred σ) : (c ∧ (∀ x, f x ↝ q)) |-tl- ((∃ x, f x) ↝ q) := by
  tstart hc h
  trewrite [← leads_to_exists_lhs]
  guard_target =ₛ Entails [⟨"hc", c⟩, ⟨"h", [tlfml| ∀ x, f x ↝ q]⟩] [tlfml| ∀ x, f x ↝ q]
  tassumption

-- On a hypothesis, `trewrite [leads_to_exists_lhs] at h` rewrites in the other direction.
example {α : Type} (f : α → pred σ) : (c ∧ (∀ x, f x ↝ q)) |-tl- ((∃ x, f x) ↝ q) := by
  tstart hc h
  trewrite [leads_to_exists_lhs] at h
  guard_target =ₛ Entails [⟨"hc", c⟩, ⟨"h", [tlfml| (∃ x, f x) ↝ q]⟩] [tlfml| (∃ x, f x) ↝ q]
  tassumption

-- The implication form closes the goal with `tapply`.
example {α : Type} (f : α → pred σ) : (c ∧ (∀ x, f x ↝ q)) |-tl- ((∃ x, f x) ↝ q) := by
  tstart hc h
  tapply leads_to_exists_lhs' h

-- `thave` derives the `∃` form from the hypothesis.
example {α : Type} (f : α → pred σ) : (∀ x, f x ↝ q) |-tl- ((∃ x, f x) ↝ q) := by
  tstart h
  thave h' := leads_to_exists_lhs' h
  guard_target =ₛ Entails [⟨"h", [tlfml| ∀ x, f x ↝ q]⟩, ⟨"h'", [tlfml| (∃ x, f x) ↝ q]⟩]
    [tlfml| (∃ x, f x) ↝ q]
  tassumption

-- Without an argument, `tapply` leaves one leads-to goal for each value of the bound variable.
example {α : Type} (f : α → pred σ) (hf : ∀ x, (c) |-tl- (f x ↝ q)) : (c) |-tl- ((∃ x, f x) ↝ q) := by
  tstart hc
  tapply leads_to_exists_lhs'
  tintro x
  guard_target =ₛ Entails [⟨"hc", c⟩] [tlfml| f x ↝ q]
  exact hf x

-- A binder predicate becomes a pure guard in each case.
example (f : Nat → pred σ) : (∀ n, (⌞ n < 3 ⌟ ∧ f n) ↝ q) |-tl- ((∃ n < 3, f n) ↝ q) := by
  tstart h
  tapply leads_to_exists_lhs' h

-- The `∨` rule in implication form.
example : (c ∧ (p ↝ r) ∧ (q ↝ r)) |-tl- ((p ∨ q) ↝ r) := by
  tstart hc hp hq
  tapply leads_to_or_lhs' hp hq

/-! ### A pure proposition on the left -/

example (φ : Prop) (h : φ → (c) |-tl- (p ↝ q)) : (c) |-tl- ((⌞ φ ⌟ ∧ p) ↝ q) := by
  tstart hc
  trewrite [← leads_to_pure_and_lhs]
  tintro hφ
  exact h hφ

example (φ : Prop) (hφ : φ) : ((⌞ φ ⌟ ∧ p) ↝ q) |-tl- (p ↝ q) := by
  tstart h
  trewrite [← leads_to_pure_and_lhs] at h
  tapply h hφ

/-! ### From an always-implication -/

example : (c ∧ (p ⇒ q)) |-tl- (p ↝ q) := by
  tstart hc h
  tapply leads_to_of_always_implies h

-- Without an argument, the goal becomes the always-implication.
example : (c ∧ (p ⇒ q)) |-tl- (p ↝ q) := by
  tstart hc h
  tapply leads_to_of_always_implies
  guard_target =ₛ Entails [⟨"hc", c⟩, ⟨"h", [tlfml| p ⇒ q]⟩] [tlfml| p ⇒ q]
  tassumption

/-! ### One-sided consequence -/

-- Strengthen the left side.
example : (c ∧ (p ⇒ q) ∧ (q ↝ r)) |-tl- (p ↝ r) := by
  tstart hc h1 h2
  tapply leads_to_conseq_lhs h1 h2

-- With only the implication supplied, the leads-to remains as the goal.
example : (c ∧ (p ⇒ q) ∧ (q ↝ r)) |-tl- (p ↝ r) := by
  tstart hc h1 h2
  tapply leads_to_conseq_lhs h1
  guard_target =ₛ Entails [⟨"hc", c⟩, ⟨"h1", [tlfml| p ⇒ q]⟩, ⟨"h2", [tlfml| q ↝ r]⟩] [tlfml| q ↝ r]
  tassumption

-- Weaken the right side.
example : (c ∧ (p ↝ q) ∧ (q ⇒ r)) |-tl- (p ↝ r) := by
  tstart hc h1 h2
  tapply leads_to_conseq_rhs h2 h1

example : (c ∧ (p ↝ q) ∧ (q ⇒ r)) |-tl- (p ↝ r) := by
  tstart hc h1 h2
  tapply leads_to_conseq_rhs h2
  guard_target =ₛ Entails [⟨"hc", c⟩, ⟨"h1", [tlfml| p ↝ q]⟩, ⟨"h2", [tlfml| q ⇒ r]⟩] [tlfml| p ↝ q]
  tassumption

/-! ### Generic lemmas of a downstream proof

Each example restates a generic lemma that a downstream liveness proof had to prove by hand
(7 to 15 lines each), under the name it had there. With the rules above, each takes one or two
lines after `tstart`. -/

-- `lt_exists_elim`
example {α : Sort v} (f : α → pred σ) : ((∀ x, f x ↝ q) ∧ (p ⇒ ∃ x, f x)) |-tl- (p ↝ q) := by
  tstart h hcover
  tapply leads_to_conseq_lhs hcover
  tapply leads_to_exists_lhs' h

-- `lt_exists_elim`, rewriting the hypothesis instead
example {α : Sort v} (f : α → pred σ) : ((∀ x, f x ↝ q) ∧ (p ⇒ ∃ x, f x)) |-tl- (p ↝ q) := by
  tstart h hcover
  trewrite [leads_to_exists_lhs] at h
  tapply leads_to_conseq_lhs hcover h

-- `lt_of_imp`
example : (p ⇒ q) |-tl- (p ↝ q) := by
  tstart h
  tapply leads_to_of_always_implies h

-- `lt_conseq_lhs`
example : ((p ⇒ q) ∧ (q ↝ r)) |-tl- (p ↝ r) := by
  tstart h1 h2
  tapply leads_to_conseq_lhs h1 h2

-- `lt_conseq_rhs`
example : ((p ↝ q) ∧ (q ⇒ r)) |-tl- (p ↝ r) := by
  tstart h1 h2
  tapply leads_to_conseq_rhs h2 h1

-- `lt_cases2`
example : ((p ⇒ (r ∨ s)) ∧ (r ↝ q) ∧ (s ↝ q)) |-tl- (p ↝ q) := by
  tstart hsplit hr hs
  tapply leads_to_conseq_lhs hsplit
  tapply leads_to_or_lhs' hr hs

-- `lt_cases2`, with the equation `leads_to_or_lhs`
example : ((p ⇒ (r ∨ s)) ∧ (r ↝ q) ∧ (s ↝ q)) |-tl- (p ↝ q) := by
  tstart hsplit hr hs
  tapply leads_to_conseq_lhs hsplit
  trewrite [← leads_to_or_lhs]
  tsplit_ands <;> tassumption

-- `lt_trans2`, which was already `leads_to_trans`
example : ((p ↝ q) ∧ (q ↝ r)) |-tl- (p ↝ r) := by
  tstart h1 h2
  tapply leads_to_trans h1 h2

/-! ### Curried WF1 and SF1 -/

-- After `trevert hnext hfair`, the goal is the conclusion of `wf1_original'`, and `tsplit_ands`
-- leaves its three premises in the remaining context.
example (next a : action σ)
    (h1 : |-tl- (p ∧ ⟨next⟩ ⇒ ◯ (p ∨ q))) (h2 : |-tl- (p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q))
    (h3 : |-tl- (p ⇒ Enabled a)) :
    (c ∧ □ ⟨next⟩ ∧ 𝒲ℱ a) |-tl- (p ↝ q) := by
  tstart hc hnext hfair
  trevert hnext hfair
  guard_target =ₛ Entails [⟨"hc", c⟩] [tlfml| □ ⟨next⟩ → 𝒲ℱ a → p ↝ q]
  tapply wf1_original'
  tsplit_ands
  · guard_target =ₛ Entails [⟨"hc", c⟩] [tlfml| p ∧ ⟨next⟩ ⇒ ◯ (p ∨ q)]
    tapply h1
  · guard_target =ₛ Entails [⟨"hc", c⟩] [tlfml| p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q]
    tapply h2
  · guard_target =ₛ Entails [⟨"hc", c⟩] [tlfml| p ⇒ Enabled a]
    tapply h3

example (next a : action σ)
    (h1 : |-tl- (p ∧ ⟨next⟩ ⇒ ◯ (p ∨ q))) (h2 : |-tl- (p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q))
    (h3 : |-tl- (□ p ⇒ ◇ Enabled a)) :
    (c ∧ □ ⟨next⟩ ∧ 𝒮ℱ a) |-tl- (p ↝ q) := by
  tstart hc hnext hfair
  trevert hnext hfair
  guard_target =ₛ Entails [⟨"hc", c⟩] [tlfml| □ ⟨next⟩ → 𝒮ℱ a → p ↝ q]
  tapply sf1_original'
  tsplit_ands
  · guard_target =ₛ Entails [⟨"hc", c⟩] [tlfml| p ∧ ⟨next⟩ ⇒ ◯ (p ∨ q)]
    tapply h1
  · guard_target =ₛ Entails [⟨"hc", c⟩] [tlfml| p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q]
    tapply h2
  · guard_target =ₛ Entails [⟨"hc", c⟩] [tlfml| □ p ⇒ ◇ Enabled a]
    tapply h3

-- A whole proof with weak fairness of a group of actions, as in `LentilTest/ActionFormula.lean`,
-- without `trewrite [← Lentil.and_imp]`.
example (next A B : action σ) (p q : σ → Prop)
    (hstay : ∀ s s', p s → next s s' → p s' ∨ q s')
    (hhelp : ∀ s s', p s → next s s' → A s s' ∨ B s s' → q s')
    (hen : ∀ s, p s → enabled A s ∨ enabled B s) :
    (□ ⟨ next ⟩ ∧ 𝒲ℱ (A ∨ B)) |-tl- (⌜ p ⌝ ↝ ⌜ q ⌝) := by
  tstart hnext hfair
  trevert hnext hfair
  tapply wf1_original'
  tsplit_ands
  all_goals tsimp_action_of_pred
  all_goals tmonotone
  all_goals tfinite_window
  all_goals grind

end Lentil.Test.LeadsTo
