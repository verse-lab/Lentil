module

public import Lentil.Basic
public import Lentil.Tactics.Basic
public import Lentil.Gadgets.TheoremLifting

@[expose] public section

/-! Basic theorems about Lentil. -/

open Classical LentilLib

-- `And`
#tl_lift and_not_self_iff and_assoc
#tl_lift And.left => Lentil.and_left
#tl_lift And.right => Lentil.and_right
#tl_lift and_left_comm and_imp

-- `Or`
#tl_lift Or.inl => Lentil.or_inl
#tl_lift Or.inr => Lentil.or_inr
#tl_lift Or.elim => Lentil.or_elim

-- `Iff`
#tl_lift iff_def => Lentil.tl_iff_def

-- `∀`, `∃`
#tl_lift LentilLib.forall_unit LentilLib.exists_unit

-- `Decidable`, but we are in the classical setting
#tl_lift Decidable.not_not
#tl_lift Decidable.em => Lentil.excluded_middle

namespace Lentil

section playground

variable {σ : Type u}

private theorem dual_lemma (p q : pred σ) : ¬ p =tl= ¬ q → (p) =tl= (q) := by
  unfold tl_not ; intro h ; funext e i ; have := congrFun (congrFun h e) i ; aesop

section structural

theorem impl_intro (p q : pred σ) : |-tl- (p → q) = (p) |-tl- (q) := rfl

theorem impl_decouple {p q : pred σ} : |-tl- (p → q) → |-tl- (p) → |-tl- (q) := by
  tunfold_simp ; aesop

theorem and_pred_implies_split (Γ p q : pred σ) : (Γ) |-tl- (p ∧ q) = ((Γ) |-tl- (p) ∧ (Γ) |-tl- (q)) := by
  tunfold_simp ; aesop

theorem valid_eq_true_implies (p : pred σ) : |-tl- (p) = ((⊤) |-tl- (p)) := by
  tunfold_simp

theorem and_valid_split (p q : pred σ) : |-tl- (p ∧ q) = (|-tl- (p) ∧ |-tl- (q)) := by
  tunfold_simp ; aesop

theorem impl_intro_add_r (p q r : pred σ) : (r) |-tl- (p → q) = (r ∧ p) |-tl- (q) := by
  tunfold_simp

theorem impl_drop_hyp_one_r {p q : pred σ} (r : pred σ) : (p) |-tl- (q) → (p ∧ r) |-tl- (q) := by
  tunfold_simp ; aesop

end structural

section one

section one_explicit

variable (p : pred σ)

-- FIXME: These should be automatically generated
theorem and_true (p : pred σ) : (p ∧ ⊤) =tl= (p) := by funext e i ; tunfold_simp'

theorem true_and (p : pred σ) : (⊤ ∧ p) =tl= (p) := by funext e i ; tunfold_simp'

theorem or_false (p : pred σ) : (p ∨ ⊥) =tl= (p) := by funext e i ; tunfold_simp'

theorem false_or (p : pred σ) : (⊥ ∨ p) =tl= (p) := by funext e i ; tunfold_simp'

theorem imp_true (p : pred σ) : (p → ⊤) =tl= (⊤) := by funext e i ; tunfold_simp'

theorem always_true :
  letI lhs : pred σ := [tlfml| □ ⊤]
  ((lhs)) =tl= (⊤) := by funext e i ; tunfold_simp'

theorem eventually_true :
  letI lhs : pred σ := [tlfml| ◇ ⊤]
  ((lhs)) =tl= (⊤) := by funext e i ; tunfold_simp'

theorem later_true :
  letI lhs : pred σ := [tlfml| ◯ ⊤]
  ((lhs)) =tl= (⊤) := by funext e i ; tunfold_simp'

theorem always_intro : (|-tl- (p)) = (|-tl- (□ p)) := by
  tunfold_simp ; constructor
  · aesop
  · intro h e i ; exact h e i 0

theorem later_eventually_comm : (◯ ◇ p) =tl= (◇ ◯ p) := by
  funext e i ; tunfold_simp ; grind

end one_explicit

theorem always_weaken {p : pred σ} : □ p |-tl- (p) := by
  tunfold_simp ; intro e i h ; simpa using h 0

section one_modal_rewrites

variable (p : pred σ)

theorem not_always : (¬ □ p) =tl= (◇ ¬ p) := by
  funext e i ; tunfold_simp

@[tldual]
theorem not_eventually : (¬ ◇ p) =tl= □ ¬ p := by
  funext e i ; tunfold_simp

theorem eventually_to_always : ◇ p =tl= ¬ □ ¬ p := by
  funext e i ; tunfold_simp

theorem always_idem : (□ □ p) =tl= □ p := by
  funext e i ; tunfold_simp
  constructor <;> intro h
  · intro k ; exact h k 0
  · intro k l ; simpa [Nat.add_assoc] using h (k + l)

theorem always_to_always_always : □ p |-tl- □ □ p := by rw [always_idem]

@[tldual]
theorem eventually_idem : (◇ ◇ p) =tl= ◇ p := by
  apply dual_lemma ; simp [not_eventually, always_idem]

theorem always_eventually_always : (□ ◇ □ p) =tl= ◇ □ p := by
  funext e i ; tunfold_simp
  constructor
  · intro h ; exact h 0
  · intro ⟨kk, h⟩ k
    exists kk
    intro k2
    have hq : i + k + kk + k2 = i + kk + (k + k2) := by omega
    rw [hq] ; apply h

@[tldual]
theorem eventually_always_eventually : (◇ □ ◇ p) =tl= □ ◇ p := by
  apply dual_lemma ; simp [not_eventually, not_always, always_eventually_always]

theorem always_eventually_idem : (□ ◇ □ ◇ p) =tl= □ ◇ p := by
  simp [eventually_always_eventually, always_idem]

@[tldual]
theorem eventually_always_idem : (◇ □ ◇ □ p) =tl= ◇ □ p := by
  simp [always_eventually_always, eventually_idem]

theorem always_unroll : □ p =tl= (p ∧ ◯ □ p) := by
  funext e i ; tunfold_simp
  constructor
  · intro h ; apply And.intro (h 0)
      (by intro k ; simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (k + 1))
  · intro ⟨h0, hs⟩ k
    cases k with
    | zero => simpa using h0
    | succ k => simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs k

end one_modal_rewrites

/-- The finite prefix of `p` of depth `n`.  Depth zero observes `p` now;
depth `n + 1` additionally observes one more shifted copy of `p`. -/
def alwaysPrefix (p : pred σ) : Nat → pred σ
  | 0 => p
  | n + 1 => tl_and p (later (alwaysPrefix p n))

/-- An `always` assumption can be weakened to any finite prefix. -/
theorem always_weaken_n {p : pred σ} (n : Nat) :
    (□ p) |-tl- (alwaysPrefix p n) := by
  induction n with
  | zero => apply always_weaken
  | succ n ih =>
    rw [alwaysPrefix, always_unroll]
    generalize alwaysPrefix p n = x at *
    generalize always p = y at *
    tunfold_simp
    grind

end one

attribute [tlsimp] not_not not_always not_eventually always_idem eventually_idem
  always_eventually_always eventually_always_eventually
  always_eventually_idem eventually_always_idem

section two

-- the following: about modal operators

section two_modal_rewrites

variable (p q : pred σ)

theorem always_pred_implies : ((□ p) |-tl- (q)) = ((□ p) |-tl- (□ q)) := by
  tunfold_simp ; constructor
  · intro h e i hp k
    apply h
    intro l
    simpa [Nat.add_assoc] using hp (k + l)
  · intro h e i hp
    simpa using h e i hp 0

end two_modal_rewrites

theorem always_and_eventually {p q : pred σ} : (◇ p ∧ □ q) |-tl- (◇ (p ∧ q)) := by
  tunfold_simp ; aesop

theorem later_monotone {p q : pred σ} : (p) |-tl- (q) → ◯ p |-tl- ◯ q := by
  tunfold_simp ; aesop

theorem later_monotone' {p q : pred σ} : |-tl- ((p ⇒ q) → (◯ p → ◯ q)) := by
  tunfold_simp ; aesop

theorem always_monotone {p q : pred σ} : (p) |-tl- (q) → □ p |-tl- □ q := by
  tunfold_simp ; aesop

theorem always_monotone' {p q : pred σ} : |-tl- ((p ⇒ q) → (□ p → □ q)) := by
  tunfold_simp ; aesop

theorem eventually_monotone {p q : pred σ} : (p) |-tl- (q) → ◇ p |-tl- ◇ q := by
  tunfold_simp ; aesop

theorem eventually_monotone' {p q : pred σ} : |-tl- ((p ⇒ q) → (◇ p → ◇ q)) := by
  tunfold_simp ; aesop

theorem always_eventually_monotone {p q : pred σ} : (p) |-tl- (q) → (□ ◇ p) |-tl- (□ ◇ q) := by
  intro h ; apply always_monotone ; apply eventually_monotone ; assumption

theorem eventually_always_monotone {p q : pred σ} : (p) |-tl- (q) → (◇ □ p) |-tl- (◇ □ q) := by
  intro h ; apply eventually_monotone ; apply always_monotone ; assumption

end two

section two'

section binary_rewrites

variable (p q : pred σ)

/- NOTE: in principle we can derive the following via metaprogramming,
   but these proofs are so short, so why bother ... -/
theorem later_and : (◯ (p ∧ q)) =tl= (◯ p ∧ ◯ q) := by
  funext e i ; tunfold_simp

theorem later_implies : (◯ (p → q)) =tl= (◯ p → ◯ q) := by
  funext e i ; tunfold_simp

theorem always_and : (□ (p ∧ q)) =tl= (□ p ∧ □ q) := by
  funext e i ; tunfold_simp ; aesop

end binary_rewrites

/-- uni-direction, splitting the `∧` inside `◇` -/
@[tldual]
theorem eventually_and_split {p q : pred σ} : (◇ (p ∧ q)) |-tl- (◇ p ∧ ◇ q) := by
  tunfold_simp ; aesop

section binary_distrib_rewrites

variable (p q : pred σ)

-- NOTE: this __DOES NOT__ apply if we change `∧` into `∀`, unless, e.g. `α` is finite!
theorem eventually_always_and_distrib : (◇ □ (p ∧ q)) =tl= (◇ □ p ∧ ◇ □ q) := by
  funext e i ; apply propext ; constructor
  · rw [always_and] ; exact eventually_and_split e i
  · rintro ⟨⟨n1, h1⟩, ⟨n2, h2⟩⟩
    refine ⟨n1 + n2, fun k => ⟨?_, ?_⟩⟩
    · simpa only [Nat.add_assoc] using h1 (n2 + k)
    · simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h2 (n1 + k)

end binary_distrib_rewrites

end two'

end playground

-- FIXME: Better name
section more

theorem forall_elim {α : Type u} {β : Sort v} {p : β → pred α} {Γ : pred α} :
  (∀ x, (Γ) |-tl- ((p x))) = ((Γ) |-tl- (∀ x, (p x))) := by tunfold_simp ; grind

theorem exists_elim {α : Type u} {β : Sort v} {p : β → pred α} {Γ : pred α} (x : β) :
  ((Γ) |-tl- ((p x))) → ((Γ) |-tl- (∃ x, (p x))) := by tunfold_simp ; grind

end more

section pure

theorem pred_implies_pure {p : Prop} : p → @pred_implies α q (pure_pred p) := by tunfold_simp ; grind

theorem pure_fact_intro {α : Type u} {Γ p : pred α} {q : Prop} :
  (q → ((Γ) |-tl- (p))) = ((Γ) |-tl- (⌞ q ⌟ → p)) := by tunfold_simp ; grind

end pure

end Lentil
