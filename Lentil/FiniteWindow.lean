module

public import Lentil.Basic

public section

namespace Lentil

/-- Agreement on the next `n` states suffices to give `p` the same truth value.
The action-formula elaborator infers `n` and accepts widths of at most two. -/
class HasFiniteWindow {σ : Type u} (p : pred σ) (n : outParam Nat) : Prop where
  congr {e t : exec σ} {i j : Nat} :
    (∀ k, k < n → e (i + k) = t (j + k)) → (p e i ↔ p t j)

variable {σ : Type u} {p q : pred σ} {n m : Nat}

instance (P : Prop) : HasFiniteWindow (pure_pred (α := σ) P) 0 := ⟨fun _ => Iff.rfl⟩
instance : HasFiniteWindow (tl_true (α := σ)) 0 := inferInstanceAs (HasFiniteWindow (pure_pred True) 0)
instance : HasFiniteWindow (tl_false (α := σ)) 0 := inferInstanceAs (HasFiniteWindow (pure_pred False) 0)

instance (g : σ → Prop) : HasFiniteWindow (state_pred g) 1 where
  congr {e t i j} h := by
    change g (e (i + 0)) ↔ g (t (j + 0))
    rw [h 0 (by decide)]

instance (a : action σ) : HasFiniteWindow (action_pred a) 2 where
  congr {e t i j} h := by
    change a (e (i + 0)) (e (i + 1)) ↔ a (t (j + 0)) (t (j + 1))
    rw [h 0 (by decide), h 1 (by decide)]

instance (a : action σ) : HasFiniteWindow (tl_enabled a) 1 :=
  inferInstanceAs (HasFiniteWindow (state_pred (enabled a)) 1)

private theorem binary (op : Prop → Prop → Prop) [hp : HasFiniteWindow p n] [hq : HasFiniteWindow q m] :
    HasFiniteWindow (fun e i => op (p e i) (q e i)) (max n m) where
  congr {e t i j} h := by
    change op (p e i) (q e i) ↔ op (p t j) (q t j)
    rw [propext (hp.congr fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_max_left ..))),
        propext (hq.congr fun k hk => h k (Nat.lt_of_lt_of_le hk (Nat.le_max_right ..)))]

instance [HasFiniteWindow p n] [HasFiniteWindow q m] : HasFiniteWindow (tl_and p q) (max n m) :=
  binary And
instance [HasFiniteWindow p n] [HasFiniteWindow q m] : HasFiniteWindow (tl_or p q) (max n m) :=
  binary Or
instance [HasFiniteWindow p n] [HasFiniteWindow q m] : HasFiniteWindow (tl_implies p q) (max n m) :=
  binary (fun a b => a → b)
instance [HasFiniteWindow p n] [HasFiniteWindow q m] : HasFiniteWindow (tl_iff p q) (max n m) :=
  binary Iff

instance [hp : HasFiniteWindow p n] : HasFiniteWindow (tl_not p) n :=
  ⟨fun h => not_congr (hp.congr h)⟩

instance {α : Sort v} (f : α → pred σ) [hf : ∀ x, HasFiniteWindow (f x) n] :
    HasFiniteWindow (tl_forall f) n :=
  ⟨fun h => forall_congr' fun x => (hf x).congr h⟩

instance {α : Sort v} (f : α → pred σ) [hf : ∀ x, HasFiniteWindow (f x) n] :
    HasFiniteWindow (tl_exists f) n :=
  ⟨fun h => exists_congr fun x => (hf x).congr h⟩

instance [hp : HasFiniteWindow p n] : HasFiniteWindow (later p) (n + 1) where
  congr h := hp.congr fun k hk => by
    simpa only [Nat.add_right_comm _ 1 k, Nat.add_assoc] using h (k + 1) (Nat.succ_lt_succ hk)

end Lentil
