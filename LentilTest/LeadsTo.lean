import Lentil

/- Tests for the leads-to rules and the curried fairness rules in ordinary Lean proofs. -/

namespace Lentil.Test.LeadsTo

open Lentil

variable {σ : Type u} (p q r s c : pred σ)

example {α : Type} (f : α → pred σ) : (c ∧ (∀ x, f x ↝ q)) |-tl- ((∃ x, f x) ↝ q) := by
  intro e i ⟨_, h⟩
  exact leads_to_exists_lhs' e i h

example {α : Type} (f : α → pred σ) (hf : ∀ x, (c) |-tl- (f x ↝ q)) : (c) |-tl- ((∃ x, f x) ↝ q) := by
  intro e i hc
  exact leads_to_exists_lhs' e i (fun x => hf x e i hc)

example (f : Nat → pred σ) : (∀ n, (⌞ n < 3 ⌟ ∧ f n) ↝ q) |-tl- ((∃ n < 3, f n) ↝ q) := by
  exact leads_to_exists_lhs'

example (φ : Prop) (h : φ → (c) |-tl- (p ↝ q)) : (c) |-tl- ((⌞ φ ⌟ ∧ p) ↝ q) := by
  rw [← leads_to_pure_and_lhs]
  intro e i hc hφ
  exact h hφ e i hc

example (φ : Prop) (hφ : φ) : ((⌞ φ ⌟ ∧ p) ↝ q) |-tl- (p ↝ q) := by
  rw [← leads_to_pure_and_lhs]
  exact fun _ _ h => h hφ

example {α : Sort v} (f : α → pred σ) : ((∀ x, f x ↝ q) ∧ (p ⇒ ∃ x, f x)) |-tl- (p ↝ q) := by
  intro e i ⟨h, hcover⟩
  exact leads_to_conseq_lhs e i hcover (leads_to_exists_lhs' e i h)

example : ((p ↝ q) ∧ (q ⇒ r)) |-tl- (p ↝ r) := by
  intro e i ⟨hpq, hqr⟩
  exact leads_to_conseq_rhs e i hqr hpq

example : ((p ⇒ (r ∨ s)) ∧ (r ↝ q) ∧ (s ↝ q)) |-tl- (p ↝ q) := by
  intro e i ⟨hsplit, hr, hs⟩
  exact leads_to_conseq_lhs e i hsplit (leads_to_or_lhs' e i hr hs)

example : ((p ↝ q) ∧ (q ↝ r)) |-tl- (p ↝ r) := by
  intro e i ⟨hpq, hqr⟩
  exact leads_to_trans e i hpq hqr

example (next a : action σ)
    (h1 : |-tl- (p ∧ ⟨next⟩ ⇒ ◯ (p ∨ q))) (h2 : |-tl- (p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q))
    (h3 : |-tl- (p ⇒ Enabled a)) :
    (c ∧ □ ⟨next⟩ ∧ 𝒲ℱ a) |-tl- (p ↝ q) := by
  intro e i ⟨_, hnext, hfair⟩
  exact wf1_original' next a e i ⟨h1 e i, h2 e i, h3 e i⟩ hnext hfair

example (next a : action σ)
    (h1 : |-tl- (p ∧ ⟨next⟩ ⇒ ◯ (p ∨ q))) (h2 : |-tl- (p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q))
    (h3 : |-tl- (□ p ⇒ ◇ Enabled a)) :
    (c ∧ □ ⟨next⟩ ∧ 𝒮ℱ a) |-tl- (p ↝ q) := by
  intro e i ⟨_, hnext, hfair⟩
  exact sf1_original' next a e i ⟨h1 e i, h2 e i, h3 e i⟩ hnext hfair

end Lentil.Test.LeadsTo
