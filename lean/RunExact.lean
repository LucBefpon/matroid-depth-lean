/-
Direct exhaustive solver on a bounded restriction. Fuel is the number
of further strict splits allowed on a path. The input size suffices.
-/
import PrintTree
import DualCost
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {r : List α → Int} {ask : List α → Bool}
variable {a b : Answer α} {os : List (Answer α)}

def best (a : Answer α) : List (Answer α) → Answer α
  | [] => a
  | b :: os =>
    let c := best a os
    if b.height < c.height then b else c

def trial (solve : (List α → Int) → List α → Answer α)
    (r : List α → Int) (xs : List α) (uv : List α × List α) : Answer α :=
  let charge := r uv.1 + r uv.2 - r xs
  let left := solve (reduced r uv.2) uv.1
  let right := solve (reduced r uv.1) uv.2
  merge xs charge left right

def search : Nat → (List α → Int) → List α → Answer α
  | 0, r, xs => chain xs (r xs)
  | f + 1, r, xs =>
    best (chain xs (r xs)) ((live xs).map (trial (search f) r xs))

def solveRank (r : List α → Int) (xs : List α) := search xs.length r xs

def solve [DecidableEq α] (ask : List α → Bool) (xs : List α) := solveRank (readRank ask) xs

theorem best_from (a : Answer α) (os : List (Answer α)) : best a os = a ∨ best a os ∈ os := by
  induction os with
  | nil => exact Or.inl rfl
  | cons b os ih =>
    rw [best]
    split
    · exact Or.inr List.mem_cons_self
    · rcases ih with e|m
      · exact Or.inl e
      · exact Or.inr (List.mem_cons_of_mem b m)

theorem best_le (a : Answer α) (os : List (Answer α)) (b : Answer α) (m : b = a ∨ b ∈ os) :
    (best a os).height ≤ b.height := by
  induction os with
  | nil =>
    rw [best]
    rcases m with e|h
    · rw [e]; exact Int.le_refl _
    · simp at h
  | cons x os ih =>
    rw [best]
    simp only [List.mem_cons] at m
    by_cases e : b = x
    · subst b; split <;> omega
    have v := ih (by grind only)
    split <;> omega

variable [Ground α] {M : Mat α} {t : Int} {f : Nat}

/-- Every call, even one stopped before the terminal depth, prints a valid tree. -/
theorem search_sound (a : SoundRank M (labels xs) r) (nd : xs.Nodup) (f : Nat) :
    Realizes M (labels xs) (search f r xs) := by
  induction f generalizing M xs r with
  | zero => rw [search,a xs (sub_refl _)]; exact chain_valid _ _
  | succ f ih =>
    rw [search]
    rcases best_from (chain xs (r xs)) ((live xs).map (trial (search f) r xs)) with h|h
    · rw [h,a xs (sub_refl _)]; exact chain_valid _ _
    obtain ⟨⟨us,vs⟩,livecut,u⟩ := List.mem_map.mp h
    rw [← u]
    obtain ⟨p,q,d,e,_,_⟩ := live_valid nd livecut
    have l : labels us ⊆ labels xs := by sets
    have k : labels vs ⊆ labels xs := by sets
    have left := ih (a.reduced (xs := vs) (un_sub k l)) p
    have right := ih (a.reduced (xs := us) (un_sub l k)) q
    simp only [trial,a us l,a vs k,a xs (sub_refl _)]
    have g := Realizes.merge d e left right
    unfold connect at g
    rwa [e] at g

theorem small_optimum (tr : HasTree M E t) (h : n E ≤ 1) : M E ≤ t := by
  have lower := tr.nonneg
  by_cases e : t = 0
  · subst_vars
    rw [tr.zero_rank]; exact Int.le_refl _
  · have := M.card E
    omega

theorem search_min (a : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (tr : HasTree M (labels xs) t) (fuel : xs.length ≤ f + 1) :
    (search f r xs).height ≤ t := by
  induction f generalizing M xs r t with
  | zero =>
    rw [search,a xs (sub_refl _)]
    exact small_optimum tr (by rw [labels_count nd]; omega)
  | succ f ih =>
    rw [search]
    by_cases low : n (labels xs) ≤ 1
    · apply Int.le_trans (best_le _ _ _ (Or.inl rfl))
      rw [a xs (sub_refl _)]
      exact small_optimum tr low
    obtain ⟨A,B,na,nb,dj,eq,l,k⟩ := split_witness tr (by omega)
    obtain ⟨us,vs,w,rfl,rfl⟩ := live_all dj eq na nb
    obtain ⟨p,q,d,e,left,right⟩ := live_valid nd w
    have i : labels us ⊆ labels xs := by sets
    have j : labels vs ⊆ labels xs := by sets
    have u := ih (a.reduced (xs := vs) (un_sub j i)) p l (by omega)
    have v := ih (a.reduced (xs := us) (un_sub i j)) q k (by omega)
    apply Int.le_trans (best_le _ _ _ (Or.inr (List.mem_map_of_mem w)))
    simp only [trial,merge,a us i,a vs j,a xs (sub_refl _)]
    unfold connect at u v
    rw [e] at u v
    omega

theorem rank_exact (a : SoundRank M (labels xs) r) (nd : xs.Nodup) :
    Realizes M (labels xs) (solveRank r xs) ∧ Exact M (labels xs) (solveRank r xs).height := by
  have s := search_sound a nd xs.length
  exact ⟨s,s.tree,fun _ t => search_min a nd t (by omega)⟩

theorem solve_exact [DecidableEq α] (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    Realizes M (labels xs) (solve ask xs) ∧ Exact M (labels xs) (solve ask xs).height :=
  rank_exact a.rank nd

theorem solve_iff [DecidableEq α] (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    (solve ask xs).height ≤ t ↔ HasTree M (labels xs) t :=
  let opt := (solve_exact a nd).2
  ⟨opt.1.mono,opt.2 t⟩

end Depth.Oracle.Run
