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

/--
error: reading this formula as an action needs `Lentil.Elab.ActionFormula`, which `import Lentil` includes
-/
#guard_msgs in
example := [tlfml| 𝒲ℱ (a ∨ b)]

end Lentil.Test.ActionFormulaBasic
