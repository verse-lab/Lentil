import Lentil

namespace Lentil.Test.ModalityMisc

open Lentil Lentil.ProofMode

variable {σ : Type u} (p q r : pred σ)
variable (a : action σ)

def wrappedAlways {α : Type u} (p : pred α) : pred α := [tlfml| □ p]

attribute [tl_modality_unfold] wrappedAlways

def wrappedLater {α : Type u} (p : pred α) : pred α := [tlfml| ◯ p]

attribute [tl_modality_unfold] wrappedLater

example (h : (□ p ∧ □ r) |-tl- (q)) : (□ p ∧ □ r) |-tl- (□ q) := by
  tstart hp hr
  ttoggle_goal_under_always
  guard_target =ₛ Entails [⟨"hp", [tlfml| □ p]⟩, ⟨"hr", [tlfml| □ r]⟩] q
  exact h

example (h : (□ p ∧ □ r) |-tl- (□ q)) : (□ p ∧ □ r) |-tl- (q) := by
  tstart hp hr
  ttoggle_goal_under_always
  ttoggle_goal_under_always
  ttoggle_goal_under_always
  guard_target =ₛ Entails [⟨"hp", [tlfml| □ p]⟩, ⟨"hr", [tlfml| □ r]⟩] [tlfml| □ q]
  exact h

example {α : Type} (ps : α → pred σ) (h : ((∀ x, □ ps x) ∧ □ r) |-tl- (q)) :
    ((∀ x, □ ps x) ∧ □ r) |-tl- (□ q) := by
  tstart hp hr
  ttoggle_goal_under_always
  guard_target =ₛ Entails [⟨"hp", [tlfml| ∀ x, □ ps x]⟩, ⟨"hr", [tlfml| □ r]⟩] q
  exact h

example {α : Type} (ps : α → pred σ) (h : ((∀ x, □ ps x) ∧ q ∧ □ r) |-tl- (◇ q)) :
    ((∀ x, □ ps x) ∧ ◇ q ∧ □ r) |-tl- (◇ q) := by
  tstart hp hq hr
  tadvance hq
  guard_target =ₛ Entails [⟨"hp", [tlfml| ∀ x, □ ps x]⟩, ⟨"hq", q⟩, ⟨"hr", [tlfml| □ r]⟩] [tlfml| ◇ q]
  exact h

example (h : (p ⇒ q) |-tl- (r)) : (p ⇒ q) |-tl- (□ r) := by
  tstart hp
  ttoggle_goal_under_always
  guard_target =ₛ Entails [⟨"hp", [tlfml| p ⇒ q]⟩] r
  exact h

example (h : (wrappedAlways p) |-tl- (r)) : (wrappedAlways p) |-tl- (□ r) := by
  tstart hp
  ttoggle_goal_under_always
  guard_target =ₛ Entails [⟨"hp", wrappedAlways p⟩] r
  exact h

/--
trace: σ : Type u
p q r : pred σ
a : action σ
h : (𝒲ℱ a) |-tl- (r)
⊢ ⏎
  hwf : 𝒲ℱ a
  |-tl- r
-/
#guard_msgs in
example (h : (𝒲ℱ a) |-tl- (r)) : (𝒲ℱ a) |-tl- (□ r) := by
  tstart hwf
  ttoggle_goal_under_always
  guard_target =ₛ Entails [⟨"hwf", [tlfml| 𝒲ℱ a]⟩] r
  trace_state
  exact h

/--
trace: σ : Type u
p q r : pred σ
a : action σ
h : (𝒮ℱ a) |-tl- (r)
⊢ ⏎
  hsf : 𝒮ℱ a
  |-tl- r
-/
#guard_msgs in
example (h : (𝒮ℱ a) |-tl- (r)) : (𝒮ℱ a) |-tl- (□ r) := by
  tstart hsf
  ttoggle_goal_under_always
  guard_target =ₛ Entails [⟨"hsf", [tlfml| 𝒮ℱ a]⟩] r
  trace_state
  exact h

example (h : (p ∧ q) |-tl- (r)) :
    (wrappedAlways p ∧ wrappedAlways q) |-tl- (wrappedAlways r) := by
  tstart hp hq
  tmonotone
  guard_target =ₛ Entails [⟨"hp", p⟩, ⟨"hq", q⟩] r
  exact h

example : (□ p ∧ ◇ q ∧ □ r) |-tl- (◇ q) := by
  tstart hp hq hr
  tadvance hq
  guard_target =ₛ Entails [⟨"hp", [tlfml| □ p]⟩, ⟨"hq", q⟩, ⟨"hr", [tlfml| □ r]⟩] [tlfml| ◇ q]
  tclear hp hr
  exact fun _ _ h => ⟨0, h⟩

example (h : (𝒲ℱ a ∧ p) |-tl- (◇ q)) :
    (𝒲ℱ a ∧ ◇ p) |-tl- (◇ q) := by
  tstart hwf hp
  tadvance hp
  guard_target =ₛ Entails [⟨"hwf", [tlfml| 𝒲ℱ a]⟩, ⟨"hp", p⟩] [tlfml| ◇ q]
  exact h

example : (◇ 𝒲ℱ a) |-tl- (𝒲ℱ a) := by
  tstart h
  tadvance h
  tassumption

example (h : (𝒮ℱ a ∧ p) |-tl- (◇ q)) :
    (𝒮ℱ a ∧ ◇ p) |-tl- (◇ q) := by
  tstart hsf hp
  tadvance hp
  guard_target =ₛ Entails [⟨"hsf", [tlfml| 𝒮ℱ a]⟩, ⟨"hp", p⟩] [tlfml| ◇ q]
  exact h

example (h : (□ p ∧ q ∧ □ r) |-tl- (□ ◇ r)) :
    (□ p ∧ ◇ q ∧ □ r) |-tl- (□ ◇ r) := by
  tstart hp hq hr
  tadvance hq
  guard_target =ₛ Entails [⟨"hp", [tlfml| □ p]⟩, ⟨"hq", q⟩, ⟨"hr", [tlfml| □ r]⟩] [tlfml| □ ◇ r]
  exact h

example {P : Prop} (h : (□ p ∧ q) |-tl- (⌞ P ⌟)) :
    (□ p ∧ ◇ q) |-tl- (⌞ P ⌟) := by
  tstart hp hq
  tadvance hq
  guard_target =ₛ Entails [⟨"hp", [tlfml| □ p]⟩, ⟨"hq", q⟩] [tlfml| ⌞ P ⌟]
  exact h

example (h : (p ∧ q) |-tl- (r)) :
    (◯ p ∧ ◯ q) |-tl- (◯ r) := by
  tstart hp hq
  tstep
  guard_target =ₛ Entails [⟨"hp", p⟩, ⟨"hq", q⟩] r
  exact h

example (h : (□ p ∧ □ q) |-tl- (r)) :
    (□ p ∧ □ q) |-tl- (◯ r) := by
  tstart hp hq
  tstep
  guard_target =ₛ Entails
    [⟨"hp", [tlfml| □ p]⟩, ⟨"hq", [tlfml| □ q]⟩] r
  exact h

example (s : pred σ) (h : (□ q ∧ p ∧ r) |-tl- (s)) :
    (◯ p ∧ □ q ∧ ◯ r) |-tl- (◯ s) := by
  tstart hp hq hr
  tstep
  guard_target =ₛ Entails
    [⟨"hq", [tlfml| □ q]⟩, ⟨"hp", p⟩, ⟨"hr", r⟩] s
  exact h

example (h : (⊤) |-tl- (p)) : (⊤) |-tl- (◯ p) := by
  tstart
  tstep
  guard_target =ₛ Entails [] p
  exact h

example (h : (□ p ∧ q) |-tl- (r)) :
    (wrappedAlways p ∧ wrappedLater q) |-tl- (wrappedLater r) := by
  tstart hp hq
  tstep
  guard_target =ₛ Entails [⟨"hp", [tlfml| □ p]⟩, ⟨"hq", q⟩] r
  exact h

/--
error: tstep: expected the proof-mode goal to have a leading next (`◯`) prefix
-/
#guard_msgs in
example : (□ p) |-tl- (q) := by
  tstart hp
  tstep

/--
error: tstep: expected every temporal hypothesis to have a leading always (`□`) or next (`◯`) prefix
-/
#guard_msgs in
example : (□ p ∧ q) |-tl- (◯ r) := by
  tstart hp hq
  tstep

/--
error: ttoggle_goal_under_always: hypothesis hr is not known to be stable under `□` (no `AlwaysStable` instance applies):
  r
-/
#guard_msgs in
example : (□ p ∧ r) |-tl- (q) := by
  tstart hp hr
  ttoggle_goal_under_always

example {α : Type} (ps : α → pred σ) (h : ((∃ x, □ ps x) ∧ ◇ □ p ∧ (□ q ∨ □ r)) |-tl- (r)) :
    ((∃ x, □ ps x) ∧ ◇ □ p ∧ (□ q ∨ □ r)) |-tl- (□ r) := by
  tstart h1 h2 h3
  ttoggle_goal_under_always
  guard_target =ₛ Entails [⟨"h1", [tlfml| ∃ x, □ ps x]⟩, ⟨"h2", [tlfml| ◇ □ p]⟩,
    ⟨"h3", [tlfml| □ q ∨ □ r]⟩] r
  exact h

/--
error: tadvance: hypothesis hr is not known to be stable under `□` (no `AlwaysStable` instance applies):
  r
-/
#guard_msgs in
example : (□ p ∧ ◇ q ∧ r) |-tl- (◇ q) := by
  tstart hp hq hr
  tadvance hq

end Lentil.Test.ModalityMisc
