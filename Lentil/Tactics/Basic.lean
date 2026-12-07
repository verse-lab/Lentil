module

public import Lentil.Basic
-- Lasso uses `by_contra` and `swap` through its Lentil import.
public meta import Batteries.Tactic.Init
public meta import Batteries.Tactic.PermuteGoals

public section

namespace Lentil

attribute [tlsimp_def] leads_to weak_fairness strong_fairness tl_and tl_or tl_not tl_implies tl_iff tl_forall tl_exists tl_true tl_false always_implies
  always eventually later tl_until state_pred pure_pred action_pred action_of_pred
  valid pred_implies exec.satisfies exec.drop_drop
  tl_bigwedge tl_bigvee Foldable.fold
  valid_initial equiv_init

macro "tunfold_simp" : tactic => `(tactic| (simp [tlsimp_def] at *))

end Lentil
