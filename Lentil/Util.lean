module

public import Lean
public import Lentil.Utils.MetaUtil
public import Lentil.Utils.SyntaxUtil

public meta section

open Lean

register_option lentil.pp.useDelab : Bool := {
  defValue := true
  descr := "Use the delaborator from `Lentil.Basic` for delaboration. "
}

register_option lentil.pp.autoRenderSatisfies : Bool := {
  defValue := true
  descr := "Automatically render an application `p e` as `e |=tl= p` when `p` is a LTL formula. "
}

/-- The LTL definitions unfolded by `tunfold_simp`. -/
register_simp_attr tlsimp_def
