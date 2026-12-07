import Lentil

/- Tests for `action_of_pred` and the enabledness rules used by Veil. -/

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
  simp only [action_of_pred, tl_and, tl_or, state_pred, action_pred, later]

-- Both actions in a conjunction must admit the same successor.
example (e : exec σ) (i : Nat) :
    [tlfml| Enabled (a ∧ b)] e i ↔ ∃ s', a (e i) s' ∧ b (e i) s' := Iff.rfl

-- on a single state
example (s : σ) :
    enabled (action_of_pred [tlfml| ⌜ g ⌝ ∧ (⟨ a ⟩ ∨ ∃ n, ⟨ c n ⟩)]) s ↔
      g s ∧ (enabled a s ∨ ∃ n, enabled (c n) s) := by
  simp only [enabled_action_of_pred_state_pred_and', enabled_action_of_pred_or',
    enabled_action_of_pred_exists', action_of_pred_action_pred]

end Lentil.Test.ActionFormula
