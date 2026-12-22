/-
Flood a subset in a graph of fundamental exchanges. The routine here
also works for directed graphs, with closure under outgoing edges.
-/
import ListSets
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

abbrev Link (α : Type) := α → α → Bool

variable {a : Link α} {i y : α} {l : Nat}

structure Closed (a : Link α) (E X : S α) : Prop where
  sub : X ⊆ E
  step : ∀ ⦃u⦄, u ∈ X → ∀ ⦃v⦄, v ∈ E → a u v = true → v ∈ X

theorem Closed.self (a : Link α) (E : S α) : Closed a E E := ⟨sub_refl _,fun _ _ _ m _ => m⟩

theorem Closed.combine (p : Closed a E X) (q : Closed a E Y) :
    Closed a E (X ∪ Y) := by
  refine ⟨un_sub p.sub q.sub,?_⟩
  intro u x v e m
  rcases x with x|x
  · exact Or.inl (p.step x e m)
  · exact Or.inr (q.step x e m)

theorem Closed.chain (p : Closed a E X) (q : Closed a X Y) : Closed a E Y :=
  ⟨sub_trans q.sub p.sub,fun _ i _ j m => q.step i (p.step (q.sub i) j m) m⟩

theorem Closed.trim (p : Closed a E X) (s : Y ⊆ E) : Closed a Y (X ∩ Y) :=
  ⟨by sets,fun _ i _ j m => ⟨p.step i.1 (s j) m,j⟩⟩

variable [DecidableEq α]

def growOnce (a : Link α) (xs ys : List α) : List α :=
  xs.filter fun i => ys.contains i || ys.any (fun j => a j i)

def reach (a : Link α) (xs ys : List α) : Nat → List α
  | 0 => ys
  | k+1 => growOnce a xs (reach a xs ys k)

def flood (a : Link α) (xs ys : List α) := reach a xs ys xs.length

def block (a : Link α) (xs : List α) (i : α) := flood a xs [i]

theorem grown : i ∈ labels (growOnce a xs ys) ↔
    i ∈ labels xs ∧ (i ∈ labels ys ∨ ∃ j, j ∈ labels ys ∧ a j i = true) := by
  simp [growOnce,List.any_eq_true]

theorem grown_least (p : Closed a (labels xs) X) (v : labels ys ⊆ X) :
    labels (growOnce a xs ys) ⊆ X := by
  intro i u
  obtain ⟨e,t⟩ := grown.mp u
  rcases t with m|⟨j,m,h⟩
  · exact v m
  · exact p.step (v m) e h

theorem grown_inc (s : labels ys ⊆ labels xs) : labels ys ⊆ labels (growOnce a xs ys) :=
  fun _ u => grown.mpr ⟨s u,Or.inl u⟩

theorem grown_fixed (s : labels ys ⊆ labels xs) (w : labels (growOnce a xs ys) ⊆ labels ys) :
    Closed a (labels xs) (labels ys) :=
  ⟨s,fun i m _ t h => w (grown.mpr ⟨t,Or.inr ⟨i,m,h⟩⟩)⟩

theorem reach_least (p : Closed a (labels xs) X) (v : labels ys ⊆ X) :
    labels (reach a xs ys l) ⊆ X := by
  induction l with
  | zero => exact v
  | succ k ih => exact grown_least p ih

theorem reach_in (s : labels ys ⊆ labels xs) : labels (reach a xs ys l) ⊆ labels xs :=
  reach_least (Closed.self _ _) s

theorem reach_inc (s : labels ys ⊆ labels xs) : labels ys ⊆ labels (reach a xs ys l) := by
  induction l with
  | zero => exact sub_refl _
  | succ j ih => exact sub_trans ih (grown_inc (reach_in s))

theorem flood_nd (u : xs.Nodup) (s : labels ys ⊆ labels xs) : (flood a xs ys).Nodup := by
  cases xs with
  | nil =>
    have e : labels ys = ∅ := sub_anti (by rwa [labels_nil] at s) (empty_sub _)
    rw [labels_empty.mp e]
    simp [flood,reach]
  | cons i xs => exact filter_nd u

variable [Ground α]

theorem growth_or_stop (s : labels ys ⊆ labels xs) (l : Nat) :
    Closed a (labels xs) (labels (reach a xs ys l)) ∨
    (l : Int) ≤ n (labels (reach a xs ys l)) := by
  induction l with
  | zero => exact Or.inr (n_nonneg _)
  | succ l ih =>
    rw [reach]
    have v := reach_in (a := a) (l := l) s
    have inc := grown_inc (a := a) v
    rcases ih with h|g
    · rwa [sub_anti (grown_least h (sub_refl _)) inc,or_iff_left_of_imp (fun _ => h)]
    by_cases ok : labels (growOnce a xs (reach a xs ys l)) ⊆ labels (reach a xs ys l)
    · rw [sub_anti ok inc]
      exact Or.inl (grown_fixed v ok)
    have w := n_lt inc (fun e => ok (by rw [e]; exact sub_refl _))
    right; omega

theorem flood_closed (u : xs.Nodup) (s : labels ys ⊆ labels xs) :
    Closed a (labels xs) (labels (flood a xs ys)) := by
  rcases growth_or_stop (a := a) s xs.length with h|g
  · exact h
  rw [← labels_count u] at g
  unfold flood
  rw [eq_of_card (reach_in s) g]
  exact Closed.self _ _

theorem block_closed (u : xs.Nodup) (m : i ∈ labels xs) :
    Closed a (labels xs) (labels (block a xs i)) :=
  flood_closed u (by rw [labels_single]; exact one_sub m)

omit [Ground α] in
theorem block_contains (m : i ∈ labels xs) : i ∈ labels (block a xs i) :=
  reach_inc (by rw [labels_single]; exact one_sub m) (by rw [labels_single]; exact rfl)

omit [Ground α] in
theorem block_least (p : Closed a (labels xs) X) (m : i ∈ X) : labels (block a xs i) ⊆ X :=
  reach_least p (by rw [labels_single]; exact one_sub m)

end Depth.Oracle.Run
