import Lentil.Basic

/- Without `Lentil.Elab.ActionFormula`, as in the files that `Lentil.Elab.ActionFormula` imports,
   the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` must be a single action. -/

namespace Lentil.Test.ActionFormulaBasic

open Lentil

variable {σ : Type u} (a b : action σ) (A : Nat → action σ) (n : Nat)

example : True := by
  guard_expr [tlfml| 𝒲ℱ a ∧ Enabled (A n) ∧ 𝒮ℱ A n] =ₛ
    tl_and (weak_fairness a) (tl_and (tl_enabled (A n)) (strong_fairness (A n)))
  trivial

-- An explicit conversion supplies the action even with only `Lentil.Basic` imported.
variable (g : σ → Prop)
/-- info: [tlfml|Enabled action_of_pred [tlfml|⌜ g ⌝]] : pred σ -/
#guard_msgs in #check tl_enabled (action_of_pred (state_pred g))

example : [tlfml| Enabled action_of_pred [tlfml|⌜ g ⌝]] =
    tl_enabled (action_of_pred (state_pred g)) := rfl

/--
error: reading this formula as an action needs `Lentil.Elab.ActionFormula`, which `import Lentil` includes
-/
#guard_msgs in
example := [tlfml| 𝒲ℱ (a ∨ b)]

end Lentil.Test.ActionFormulaBasic
