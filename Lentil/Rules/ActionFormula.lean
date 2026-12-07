module

public import Lentil.Rules.ActionPred
public import Lentil.FiniteWindow

@[expose] public section

/-! Theorems about `action_of_pred`.

- The bridges turn `⟨action_of_pred p⟩` back into `p`. The ones for single connectives hold
  by `rfl` and have no side condition. `action_pred_action_of_pred` covers any formula whose
  finite window has at most two states.
- `Enabled (action_of_pred p)` distributes over `∨`, `∃` and a leading guard `⌜g⌝ ∧` or
  `⌞P⌟ ∧`. Each law is stated as an equality of formulas, and in a primed version on a
  single state.
- `action_of_pred_apply` unfolds the definition.

The simp set `action_of_pred_simp` contains the bridges for single connectives,
`action_of_pred_action_pred` and the distribution laws. -/

namespace Lentil

section action_of_pred

variable {σ : Type u}

/-! ### Unfolding -/

theorem action_of_pred_apply (p : pred σ) (s s' : σ) :
    action_of_pred p s s' = p (fun | 0 => s | _ + 1 => s') 0 := rfl

@[action_of_pred_simp]
theorem action_of_pred_action_pred (a : action σ) : action_of_pred (action_pred a) = a := rfl

/-! ### Bridges for single connectives -/

-- FIXME: These `[tlfml| ...]` looks bad
@[action_of_pred_simp]
theorem action_pred_action_of_pred_and (p q : pred σ) :
    (⟨ action_of_pred [tlfml| p ∧ q] ⟩) =tl= (⟨ action_of_pred p ⟩ ∧ ⟨ action_of_pred q ⟩) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_or (p q : pred σ) :
    (⟨ action_of_pred [tlfml| p ∨ q] ⟩) =tl= (⟨ action_of_pred p ⟩ ∨ ⟨ action_of_pred q ⟩) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_not (p : pred σ) :
    (⟨ action_of_pred [tlfml| ¬ p] ⟩) =tl= (¬ ⟨ action_of_pred p ⟩) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_implies (p q : pred σ) :
    (⟨ action_of_pred [tlfml| p → q] ⟩) =tl= (⟨ action_of_pred p ⟩ → ⟨ action_of_pred q ⟩) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_iff (p q : pred σ) :
    (⟨ action_of_pred [tlfml| p ↔ q] ⟩) =tl= (⟨ action_of_pred p ⟩ ↔ ⟨ action_of_pred q ⟩) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_forall {α : Sort v} (p : α → pred σ) :
    (⟨ action_of_pred (tl_forall p) ⟩) =tl= (∀ x, ⟨ action_of_pred (p x) ⟩) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_exists {α : Sort v} (p : α → pred σ) :
    (⟨ action_of_pred (tl_exists p) ⟩) =tl= (∃ x, ⟨ action_of_pred (p x) ⟩) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_true :
    (⟨ action_of_pred (σ := σ) [tlfml| ⊤] ⟩) =tl= (⊤) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_false :
    (⟨ action_of_pred (σ := σ) [tlfml| ⊥] ⟩) =tl= (⊥) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_pure_pred (P : Prop) :
    (⟨ action_of_pred (σ := σ) [tlfml| ⌞ P ⌟] ⟩) =tl= (⌞ P ⌟) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_state_pred (g : σ → Prop) :
    (⟨ action_of_pred [tlfml| ⌜ g ⌝] ⟩) =tl= (⌜ g ⌝) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_later_state_pred (g : σ → Prop) :
    (⟨ action_of_pred [tlfml| ◯ ⌜ g ⌝] ⟩) =tl= (◯ ⌜ g ⌝) := rfl

@[action_of_pred_simp]
theorem action_pred_action_of_pred_enabled (a : action σ) :
    (⟨ action_of_pred [tlfml| Enabled a] ⟩) =tl= (Enabled a) := rfl

/-! ### The general bridge -/

/-- `⟨action_of_pred p⟩` is `p` when `p` reads at most the current and the next state.

The default discharger of `simp` cannot prove `n ≤ 2`, so this theorem is not in
`action_of_pred_simp`. Use `simp (disch := decide) only [action_pred_action_of_pred]`, or
`rw [action_pred_action_of_pred]` followed by `decide`. -/
theorem action_pred_action_of_pred (p : pred σ) {n : Nat} [hp : HasFiniteWindow p n]
    (hn : n ≤ 2) : (⟨ action_of_pred p ⟩) =tl= (p) := by
  funext e i
  apply propext
  apply hp.congr (e := fun | 0 => e i | _ + 1 => e (i + 1)) (i := 0) (t := e) (j := i)
  intro k hk
  have : k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl <;> rfl

/-! ### Distributing `Enabled` -/

@[action_of_pred_simp]
theorem enabled_action_of_pred_or' (p q : pred σ) (s : σ) :
    enabled (action_of_pred [tlfml| p ∨ q]) s =
      (enabled (action_of_pred p) s ∨ enabled (action_of_pred q) s) :=
  propext _root_.exists_or

@[action_of_pred_simp]
theorem enabled_action_of_pred_exists' {α : Sort v} (p : α → pred σ) (s : σ) :
    enabled (action_of_pred (tl_exists p)) s = ∃ x, enabled (action_of_pred (p x)) s :=
  propext _root_.exists_comm

@[action_of_pred_simp]
theorem enabled_action_of_pred_state_pred_and' (g : σ → Prop) (p : pred σ) (s : σ) :
    enabled (action_of_pred [tlfml| ⌜ g ⌝ ∧ p]) s = (g s ∧ enabled (action_of_pred p) s) :=
  propext (_root_.exists_and_left (b := g s))

@[action_of_pred_simp]
theorem enabled_action_of_pred_pure_pred_and' (P : Prop) (p : pred σ) (s : σ) :
    enabled (action_of_pred [tlfml| ⌞ P ⌟ ∧ p]) s = (P ∧ enabled (action_of_pred p) s) :=
  propext (_root_.exists_and_left (b := P))

@[action_of_pred_simp]
theorem enabled_action_of_pred_or (p q : pred σ) :
    (Enabled (action_of_pred [tlfml| p ∨ q])) =tl=
      (Enabled (action_of_pred p) ∨ Enabled (action_of_pred q)) := by
  funext e i ; exact enabled_action_of_pred_or' p q (e i)

@[action_of_pred_simp]
theorem enabled_action_of_pred_exists {α : Sort v} (p : α → pred σ) :
    (Enabled (action_of_pred (tl_exists p))) =tl= (∃ x, Enabled (action_of_pred (p x))) := by
  funext e i ; exact enabled_action_of_pred_exists' p (e i)

@[action_of_pred_simp]
theorem enabled_action_of_pred_state_pred_and (g : σ → Prop) (p : pred σ) :
    (Enabled (action_of_pred [tlfml| ⌜ g ⌝ ∧ p])) =tl= (⌜ g ⌝ ∧ Enabled (action_of_pred p)) := by
  funext e i ; exact enabled_action_of_pred_state_pred_and' g p (e i)

@[action_of_pred_simp]
theorem enabled_action_of_pred_pure_pred_and (P : Prop) (p : pred σ) :
    (Enabled (action_of_pred [tlfml| ⌞ P ⌟ ∧ p])) =tl= (⌞ P ⌟ ∧ Enabled (action_of_pred p)) := by
  funext e i ; exact enabled_action_of_pred_pure_pred_and' P p (e i)

end action_of_pred

end Lentil

end
