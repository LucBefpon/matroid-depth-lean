/-
Collect successive components of the current graph until the number
of labels exceeds the prescribed bound. The last component is large
whenever the accumulated set is too large for a local call.
-/
import Links
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {a : Link α} {i : α} [DecidableEq α]

def gather (a : Link α) (xs : List α) (b : Int) :
    List α → List α → Option (α × List α)
  | _,[] => none
  | seen,i :: todo =>
    let s := flood a xs (i :: seen)
    if b < (s.length : Int) then some (i,s)
    else gather a xs b s todo

variable [Ground α] {b : Int}

structure Found (a : Link α) (xs : List α) (b : Int) (i : α) (ys : List α) : Prop where
  mem : i ∈ labels xs
  nd : ys.Nodup
  closed : Closed a (labels xs) (labels ys)
  above : b < n (labels ys)
  below : n (labels ys) ≤ b + n (labels (block a xs i))

theorem gather_ok (nd : xs.Nodup) (big : b < n (labels xs))
    (close : Closed a (labels xs) (labels ys)) (small : n (labels ys) ≤ b)
    (cur : labels zs ⊆ labels xs) (all : labels xs ⊆ labels ys ∪ labels zs) :
    ∃ i vs, gather a xs b ys zs = some (i,vs) ∧ Found a xs b i vs := by
  induction zs generalizing ys with
  | nil =>
    rw [labels_nil,un_empty] at all
    have := n_mono all
    omega
  | cons i zs ih =>
    rw [labels_cons] at cur all
    have m : i ∈ labels xs := cur (Or.inr rfl)
    have s : labels (i::ys) ⊆ labels xs := by
      rw [labels_cons]; exact un_sub close.sub (one_sub m)
    have u := flood_nd (a := a) nd s
    have c := flood_closed (a := a) nd s
    have v : labels (i::ys) ⊆ labels (flood a xs (i::ys)) := reach_inc s
    rw [labels_cons] at v
    rw [gather]
    split
    · next h =>
      have low : labels (flood a xs (i::ys)) ⊆ labels ys ∪ labels (block a xs i) :=
        reach_least (close.combine (block_closed nd m)) (by
          rw [labels_cons]; exact un_sub (sub_left _ _) (one_sub (Or.inr (block_contains m))))
      have := n_mono low
      have := n_un (labels ys) (labels (block a xs i))
      have := labels_count u
      exact ⟨_,_,rfl,m,u,c,by omega,by omega⟩
    · next h =>
      exact ih c (by rw [labels_count u]; omega) (by sets) (by sets)

theorem gather_first (nd : xs.Nodup) (nn : 0 ≤ b) (big : b < n (labels xs)) :
    ∃ i ys, gather a xs b [] xs = some (i,ys) ∧ Found a xs b i ys :=
  gather_ok nd big (by rw [labels_nil]; exact ⟨empty_sub _,fun _ m => False.elim (mem_nil m)⟩)
    (by rw [labels_nil,n_zero]; exact nn) (sub_refl _) (sub_right _ _)

structure Single (a : Link α) (X : S α) : Prop where
  nonempty : X ≠ ∅
  only : ∀ Y, Closed a X Y → Y ≠ ∅ → Y = X

variable {M : Mat α}

theorem Graph.single (g : Graph M E D a) (nd : xs.Nodup) (m : i ∈ labels xs) :
    Single a (labels (block a xs i)) := by
  let C := labels (block a xs i)
  have c : Closed a (labels xs) C := block_closed nd m
  have x : i ∈ C := block_contains m
  refine ⟨nonempty_of x,?_⟩
  intro Y s y
  have incl := s.sub
  by_cases w : i ∈ Y
  · exact sub_anti s.sub (block_least (c.chain s) w)
  · have q : i ∈ C \ Y := ⟨x,w⟩
    have u : C ⊆ C \ Y := block_least (c.chain (g.complement s)) q
    obtain ⟨z,k⟩ := nonempty.mp y
    exact False.elim ((u (incl k)).2 k)

omit [Ground α] [DecidableEq α] in
theorem Single.cross (c : Single a X) (s : Y ⊆ X) (y : Y ≠ ∅) (ne : Y ≠ X) :
    ∃ i, i ∈ Y ∧ ∃ j, j ∈ X \ Y ∧ a i j = true := by
  apply Classical.byContradiction
  intro no
  have p : Closed a X Y := by
    refine ⟨s,?_⟩
    intro i m j k h
    exact Classical.byContradiction fun z => no ⟨i,m,j,⟨k,z⟩,h⟩
  exact ne (c.only _ p y)

omit [DecidableEq α] in
theorem Single.neighbor (c : Single a X) (b : 1 < n X) (m : i ∈ X) :
    ∃ j, j ∈ X ∧ a i j = true := by
  obtain ⟨k,h,j,z,p⟩ := c.cross (one_sub m) (nonempty_of (show i ∈ ({i} : S α) from rfl))
    (by intro e; rw [← e,n_one] at b; omega)
  rw [mem_one.mp h] at p
  exact ⟨j,z.1,p⟩

end Depth.Oracle.Run
