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

example (next A B : action σ) (p q : σ → Prop)
    (hstay : ∀ s s', p s → next s s' → p s' ∨ q s')
    (hhelp : ∀ s s', p s → next s s' → A s s' ∨ B s s' → q s')
    (hen : ∀ s, p s → enabled A s ∨ enabled B s) :
    (□ ⟨ next ⟩ ∧ 𝒲ℱ (A ∨ B)) |-tl- (⌜ p ⌝ ↝ ⌜ q ⌝) := by
  intro e i hfair
  apply wf1_original next _ e i _ hfair
  refine ⟨?_, ?_, ?_⟩
  · intro k ⟨hp, hn⟩
    exact hstay _ _ hp hn
  · intro k ⟨hp, hn, hab⟩
    exact hhelp _ _ hp hn hab
  · intro k hp
    simp only [action_of_pred_simp]
    exact hen _ hp

-- a guarded group, written with the action-formula notation
example : (Enabled (⌜ g ⌝ ∧ (a ∨ ∃ n < 3, c n))) =tl= (⌜ g ⌝ ∧ (Enabled a ∨ ∃ n < 3, Enabled (c n))) := by
  simp only [action_of_pred_simp]

end Lentil.Test.ActionFormula
