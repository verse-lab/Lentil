import Lentil

/- Tests for `action_of_pred` and the simp set `action_of_pred_simp`. -/

namespace Lentil.Test.ActionFormula

open Lentil

variable {σ : Type u} (g h : σ → Prop) (a b : action σ) (c : Nat → action σ)

/-! ### Unfolding -/

-- the connectives distribute by `rfl`
example : action_of_pred [tlfml| ⌜ g ⌝ ∧ (⟨ a ⟩ ∨ ◯ ⌜ h ⌝)] = fun s s' => g s ∧ (a s s' ∨ h s') :=
  rfl

-- a formula that reads three states changes its meaning
example : action_of_pred [tlfml| ◯ ◯ ⌜ g ⌝] = fun _ s' => g s' := rfl

example (s s' : σ) :
    action_of_pred [tlfml| ⌜ g ⌝ ∧ (⟨ a ⟩ ∨ ◯ ⌜ h ⌝)] s s' ↔ g s ∧ (a s s' ∨ h s') := by
  simp only [action_of_pred_apply, tl_and, tl_or, state_pred, action_pred, later]

-- `action_of_pred` is one of the LTL definitions that `tunfold_defs` unfolds
example (s s' : σ) (hab : action_of_pred [tlfml| ⟨ a ⟩ ∨ ⌜ g ⌝] s s') : a s s' ∨ g s := by
  tunfold_defs
  exact hab

/-! ### Bridges -/

example : (⟨ action_of_pred [tlfml| ⌜ g ⌝ ∧ (⟨ a ⟩ ∨ ◯ ⌜ h ⌝)] ⟩) =tl= (⌜ g ⌝ ∧ (⟨ a ⟩ ∨ ◯ ⌜ h ⌝)) := by
  simp only [action_of_pred_simp]

example : (⟨ action_of_pred [tlfml| ∃ n, ⟨ c n ⟩] ⟩) =tl= (∃ n, ⟨ c n ⟩) := by
  simp only [action_of_pred_simp]

-- a binder predicate adds a pure guard
example : (⟨ action_of_pred [tlfml| ∃ n < 3, ⟨ c n ⟩] ⟩) =tl= (∃ n < 3, ⟨ c n ⟩) := by
  simp only [action_of_pred_simp]

example (P : Prop) :
    (⟨ action_of_pred [tlfml| (¬ ⟨ a ⟩ → ⊤) ∧ (⌞ P ⌟ ↔ ⊥) ∧ ∀ n, Enabled (c n)] ⟩) =tl=
      ((¬ ⟨ a ⟩ → ⊤) ∧ (⌞ P ⌟ ↔ ⊥) ∧ ∀ n, Enabled (c n)) := by
  simp only [action_of_pred_simp]

-- the bridges leave a formula that reads three states alone
/-- error: `simp` made no progress -/
#guard_msgs (substring := true) in
example : (⟨ action_of_pred [tlfml| ◯ ◯ ⌜ g ⌝] ⟩) =tl= (◯ ◯ ⌜ g ⌝) := by
  simp only [action_of_pred_simp]

/-! ### The general bridge -/

-- `◯` over a conjunction has no bridge of its own
example : (⟨ action_of_pred [tlfml| ◯ (⌜ g ⌝ ∧ ⌜ h ⌝)] ⟩) =tl= (◯ (⌜ g ⌝ ∧ ⌜ h ⌝)) := by
  simp (disch := decide) only [action_pred_action_of_pred]

example : (⟨ action_of_pred [tlfml| ◯ (⌜ g ⌝ ∧ ⌜ h ⌝)] ⟩) =tl= (◯ (⌜ g ⌝ ∧ ⌜ h ⌝)) := by
  rw [action_pred_action_of_pred] ; decide

/-- error: `simp` made no progress -/
#guard_msgs (substring := true) in
example : (⟨ action_of_pred [tlfml| ◯ ◯ ⌜ g ⌝] ⟩) =tl= (◯ ◯ ⌜ g ⌝) := by
  simp (disch := decide) only [action_pred_action_of_pred]

/-! ### Distributing `Enabled` -/

-- Both actions in a conjunction must admit the same successor.
example (e : exec σ) (i : Nat) :
    [tlfml| Enabled (a ∧ b)] e i ↔ ∃ s', a (e i) s' ∧ b (e i) s' := Iff.rfl

example : (Enabled (action_of_pred [tlfml| ⌜ g ⌝ ∧ (⟨ a ⟩ ∨ ⟨ b ⟩)])) =tl= (⌜ g ⌝ ∧ (Enabled a ∨ Enabled b)) := by
  simp only [action_of_pred_simp]

example : (Enabled (action_of_pred [tlfml| ∃ n < 3, ⟨ c n ⟩])) =tl= (∃ n < 3, Enabled (c n)) := by
  simp only [action_of_pred_simp]

-- on a single state
example (s : σ) :
    enabled (action_of_pred [tlfml| ⌜ g ⌝ ∧ (⟨ a ⟩ ∨ ∃ n, ⟨ c n ⟩)]) s ↔
      g s ∧ (enabled a s ∨ ∃ n, enabled (c n) s) := by
  simp only [action_of_pred_simp]

-- five members, of which only the last is enabled: no chain of `Or.inr`
example (a₁ a₂ a₃ a₄ a₅ : action σ) (s : σ) (h₅ : enabled a₅ s) :
    enabled (action_of_pred [tlfml| ⟨ a₁ ⟩ ∨ ⟨ a₂ ⟩ ∨ ⟨ a₃ ⟩ ∨ ⟨ a₄ ⟩ ∨ ⟨ a₅ ⟩]) s := by
  simp only [action_of_pred_simp]
  grind

/-! ### Weak fairness of a group with `wf1_original` -/

-- `𝒲ℱ (A ∨ B)` is `𝒲ℱ (action_of_pred (⟨ A ⟩ ∨ ⟨ B ⟩))`. The obligations of `wf1_original`
-- mention the group only through `⟨action_of_pred _⟩` and `Enabled (action_of_pred _)`, which
-- `tsimp_action_of_pred` turns into the members. The first obligation has no `action_of_pred`.
example (next A B : action σ) (p q : σ → Prop)
    (hstay : ∀ s s', p s → next s s' → p s' ∨ q s')
    (hhelp : ∀ s s', p s → next s s' → A s s' ∨ B s s' → q s')
    (hen : ∀ s, p s → enabled A s ∨ enabled B s) :
    (□ ⟨ next ⟩ ∧ 𝒲ℱ (A ∨ B)) |-tl- (⌜ p ⌝ ↝ ⌜ q ⌝) := by
  tstart hnext hfair
  trevert hnext hfair
  trewrite [← Lentil.and_imp]
  tapply wf1_original
  tsplit_ands
  all_goals tsimp_action_of_pred
  all_goals tmonotone
  all_goals tfinite_window
  all_goals grind

-- a guarded group, written with the action-formula notation
example : (Enabled (⌜ g ⌝ ∧ (a ∨ ∃ n < 3, c n))) =tl= (⌜ g ⌝ ∧ (Enabled a ∨ ∃ n < 3, Enabled (c n))) := by
  simp only [action_of_pred_simp]

/-! ### `tsimp_action_of_pred` -/

-- The general bridge rewrites the named hypothesis and the goal, leaving its twin untouched.
example (p : pred σ) [HasFiniteWindow p 2] :
    (⟨ action_of_pred p ⟩ ∧ ⟨ action_of_pred p ⟩) |-tl- (⟨ action_of_pred p ⟩) := by
  tstart h keep
  tsimp_action_of_pred at h ⊢
  guard_target =ₛ ProofMode.Entails [⟨"h", p⟩, ⟨"keep", [tlfml| ⟨ action_of_pred p ⟩]⟩] p
  tassumption

-- On selected hypotheses: the bridges for single connectives, the distribution of `Enabled`, and
-- the general bridge for `◯ (⌜ g ⌝ ∧ ⌜ h ⌝)`, which has no bridge of its own.
example : (⟨ action_of_pred [tlfml| ⟨ a ⟩ ∨ ◯ (⌜ g ⌝ ∧ ⌜ h ⌝)] ⟩ ∧ Enabled (⌜ g ⌝ ∧ (a ∨ b))) |-tl-
    (⟨ a ⟩ ∨ ◯ (⌜ g ⌝ ∧ ⌜ h ⌝)) := by
  tstart h1 h2
  tsimp_action_of_pred at h1 h2
  guard_target =ₛ ProofMode.Entails [⟨"h1", [tlfml| ⟨ a ⟩ ∨ ◯ (⌜ g ⌝ ∧ ⌜ h ⌝)]⟩,
    ⟨"h2", [tlfml| ⌜ g ⌝ ∧ (Enabled a ∨ Enabled b)]⟩] [tlfml| ⟨ a ⟩ ∨ ◯ (⌜ g ⌝ ∧ ⌜ h ⌝)]
  tassumption

-- On the goal, by default.
example : (Enabled a ∨ ∃ n < 3, Enabled (c n)) |-tl- (Enabled (a ∨ ∃ n < 3, c n)) := by
  tstart h
  tsimp_action_of_pred
  guard_target =ₛ ProofMode.Entails [⟨"h", [tlfml| Enabled a ∨ ∃ n < 3, Enabled (c n)]⟩]
    [tlfml| Enabled a ∨ ∃ n < 3, Enabled (c n)]
  tassumption

/-- error: tsimp_action_of_pred: goal is not an Entails sequent -/
#guard_msgs in
example : (Enabled (a ∨ b)) =tl= (Enabled a ∨ Enabled b) := by
  tsimp_action_of_pred

end Lentil.Test.ActionFormula
