module

public import Lentil.Rules.Basic

@[expose] public section

/-! Theorems about big operators (e.g., `⋀`, `⋁`). -/

open Classical LentilLib

namespace Lentil

section bigop

variable {α : Type u} {β : Type v} (f : β → pred α) (l : List β)

-- FIXME: currently we only have the definition of `fold`, but we do not specify
-- its result, so for each `Foldable` instance, we need to repeat the following proofs!
-- maybe we should revise the definitions of `bigwedge` and `bigvee` (see `Lentil/Basic.lean`)
-- also, can we get rid of the repetition?

section bigwedge

@[tlsimp]
theorem bigwedge_list_nil : (⋀ x ∈ [], (f x)) =tl= (⊤) := rfl

@[tlsimp]
theorem bigwedge_list_cons (b : β) : (⋀ x ∈ (b :: l), (f x)) =tl= ((f b) ∧ ⋀ x ∈ l, (f x)) := rfl

@[tlsimp]
theorem bigwedge_list_append (l1 l2 : List β) : (⋀ x ∈ (l1 ++ l2), (f x)) =tl= ((⋀ x ∈ l1, (f x)) ∧ ⋀ x ∈ l2, (f x)) := by
  simp only [tl_bigwedge, Foldable.fold, List.foldr_append]
  simp only [← List.foldr_map]
  generalize (l1.map f) = l1' ; clear l1
  generalize (List.foldr tl_and [tlfml|⊤] (List.map f l2)) = p ; clear l2
  -- CHECK Why so hard? No existing lemma?
  induction l1' with
  | nil => simp [true_and]
  | cons b l1' ih => simp [and_assoc, ih]

theorem bigwedge_forall_list : (⋀ x ∈ l, (f x)) =tl= (∀ x, (⌞ x ∈ l ⌟ → (f x))) := by
  induction l with
  | nil => funext e i ; apply propext ; tunfold_simp
  | cons b l ih =>
    simp [tlsimp, ih]
    funext e i ; tunfold_simp

end bigwedge

section bigvee

@[tlsimp]
theorem bigvee_list_nil : (⋁ x ∈ [], (f x)) =tl= (⊥) := rfl

@[tlsimp]
theorem bigvee_list_cons (b : β) : (⋁ x ∈ (b :: l), (f x)) =tl= ((f b) ∨ ⋁ x ∈ l, (f x)) := rfl

theorem bigvee_exists_list : (⋁ x ∈ l, (f x)) =tl= (∃ x, (⌞ x ∈ l ⌟ ∧ (f x))) := by
  induction l with
  | nil => funext e i ; tunfold_simp
  | cons b l ih =>
    simp [tlsimp, ih]
    funext e i ; tunfold_simp

end bigvee

end bigop

end Lentil
