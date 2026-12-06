module

public import Lentil.Rules.Basic
public import Lentil.Gadgets.TheoremDeriving
public import Lentil.ProofMode.Tactics
public import Lentil.ProofMode.Display

@[expose] public section

/-! Theorems about weak-fairness. -/

open Classical

namespace Lentil

section wf

variable {σ : Type u}

section wf_def

variable {a : action σ}

theorem wf_as_leads_to : (𝒲ℱ a) =tl= (□ Enabled a ↝ ⟨a⟩) := rfl

theorem wf_alt1 : (𝒲ℱ a) =tl= □ ◇ ((¬ Enabled a) ∨ □ ◇ ⟨a⟩) := by
  funext e ; unfold weak_fairness ; rw [implies_to_or] ; simp [tlsimp]
  rw [← eventually_or] ; (repeat rw [always_eventually_or_distrib]) ; simp [tlsimp]

theorem wf_alt1' : (𝒲ℱ a) =tl= □ ◇ ((¬ Enabled a) ∨ ⟨a⟩) := by
  rw [wf_alt1] ; (repeat rw [always_eventually_or_distrib]) ; simp [tlsimp]

/-- The usual presentation of weak fairness: if `a` is eventually enabled forever,
then it is taken infinitely often. -/
theorem wf_as_implies : (𝒲ℱ a) =tl= ((◇ □ Enabled a) → □ ◇ ⟨a⟩) := by
  rw [wf_alt1, implies_to_or] ; (repeat rw [always_eventually_or_distrib]) ; simp [tlsimp]

end wf_def

/-- Weak fairness after a finite prefix gives weak fairness. -/
instance prefixClosedWeakFairness (a : action σ) : ProofMode.PrefixClosed (weak_fairness a) where
  prefix_closed := by rw [wf_alt1', eventually_always_eventually]

/--
A useful rule for proving `↝`. Compared with its original presentation in
the paper "The Temporal Logic of Actions", the following version contains
some changes to make it hopefully more practical.
-/
@[tl_derive]
theorem wf1 {p q : pred σ} (next a : action σ) :
  ((p ∧ ⟨next⟩ ⇒ ◯ p ∨ ◯ q) ∧
   (p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q) ∧
   (p ⇒ Enabled a ∨ q) ∧
   (□ ⟨next⟩ ∧ 𝒲ℱ a)) |-tl- (p ↝ q) := by
  rw [wf_alt1']
  intro e i ⟨hpuntilq, haq, henable, hnext, hwf_alt⟩ k hp
  specialize hwf_alt k ; rcases hwf_alt with ⟨k1, hwf_alt⟩
  -- know that: either `q` holds between `k` and `k + k1`, or `p` holds at `k1`
  -- use `henable` to know that if it is the latter case, then `q` must hold in the next step
  have htmp : (∃ k' ≤ k1, q e (i + (k + k'))) ∨ p e (i + (k + k1)) := by
    clear hwf_alt
    induction k1 with
    | zero => right ; simpa using hp
    | succ n ih => {
      rw [← Nat.add_assoc]
      rcases ih with ⟨k', hle, ih⟩ | ih
      · left ; exists k' ; constructor ; omega ; apply ih
      · specialize hpuntilq (k + n) ⟨ih, hnext (k + n)⟩
        rcases hpuntilq with hq | hq <;> tunfold_simp'
        · right ; simpa [Nat.add_assoc] using hq
        · left ; exists (n + 1) ; aesop
    }
  rcases htmp with ⟨k', _, hq⟩ | hq <;> tunfold_simp'
  · exists k' ; simpa [Nat.add_assoc] using hq
  · rcases hwf_alt with hq2 | hq2
    · rcases henable (k + k1) hq with henabled | hq'
      · exact False.elim (hq2 (by simpa [Nat.add_assoc] using henabled))
      · exists k1 ; simpa [Nat.add_assoc] using hq'
    · exists (k1 + 1)
      specialize haq (k + k1) hq
      simpa [Nat.add_assoc] using haq (hnext (k + k1)) (by simpa [Nat.add_assoc] using hq2)

/-- A (relatively) original presentation of the `wf1` rule. -/
theorem wf1_original {p q : pred σ} (next a : action σ) :
  ((p ∧ ⟨next⟩ ⇒ ◯ (p ∨ q)) ∧
   ((p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q)) ∧
   ((p ⇒ Enabled a))) |-tl- (□ ⟨next⟩ ∧ 𝒲ℱ a → p ↝ q) := by
  tstart hpuntilq haq henable
  trintro ⟨hnext, hfair⟩
  tapply wf1 (next := next) (a := a)
  tsplit_ands
  · rw [later_or] ; tapply hpuntilq
  · tapply haq
  · intro e i ⟨_, _, henable, _⟩ k hp
    exact Or.inl (henable k hp)
  · tapply hnext
  · tapply hfair

theorem wf1_original' {p q : pred σ} (next a : action σ) :
  ((p ∧ ⟨next⟩ ⇒ ◯ (p ∨ q)) ∧
   ((p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q)) ∧
   ((p ⇒ Enabled a))) |-tl- (□ ⟨next⟩ → 𝒲ℱ a → p ↝ q) := by
  rw [← Lentil.and_imp] ; exact wf1_original next a

end wf

end Lentil
