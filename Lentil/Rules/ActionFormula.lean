module

public import Lentil.Basic

public section

namespace Lentil

variable {σ : Type u}

theorem action_of_pred_action_pred (a : action σ) : action_of_pred (action_pred a) = a := rfl

theorem enabled_action_of_pred_or' (p q : pred σ) (s : σ) :
    enabled (action_of_pred [tlfml| p ∨ q]) s =
      (enabled (action_of_pred p) s ∨ enabled (action_of_pred q) s) :=
  propext _root_.exists_or

theorem enabled_action_of_pred_exists' {α : Sort v} (p : α → pred σ) (s : σ) :
    enabled (action_of_pred (tl_exists p)) s = ∃ x, enabled (action_of_pred (p x)) s :=
  propext _root_.exists_comm

theorem enabled_action_of_pred_state_pred_and' (g : σ → Prop) (p : pred σ) (s : σ) :
    enabled (action_of_pred [tlfml| ⌜ g ⌝ ∧ p]) s = (g s ∧ enabled (action_of_pred p) s) :=
  propext (_root_.exists_and_left (b := g s))

theorem enabled_action_of_pred_pure_pred_and' (P : Prop) (p : pred σ) (s : σ) :
    enabled (action_of_pred [tlfml| ⌞ P ⌟ ∧ p]) s = (P ∧ enabled (action_of_pred p) s) :=
  propext (_root_.exists_and_left (b := P))

end Lentil
