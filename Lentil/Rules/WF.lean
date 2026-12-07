module

public import Lentil.ProofMode.Tactics.ModalityMisc

@[expose] public section

namespace Lentil

/-- Weak fairness after a finite prefix gives weak fairness. -/
instance prefixClosedWeakFairness {σ : Type u} (a : action σ) : ProofMode.PrefixClosed (weak_fairness a) where
  prefix_closed := by
    intro e i ⟨k, hfair⟩ n hen
    have enabled : [tlfml| □ Enabled a] e (i + k + n) := by
      intro j
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hen (k + j)
    obtain ⟨m, ha⟩ := hfair n enabled
    exact ⟨k + m, by simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using ha⟩

end Lentil
