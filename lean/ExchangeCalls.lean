/-
Read one basis and the answers for fundamental exchanges at that basis.
All later work on the graph uses only this table.
-/
import Sampling
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable [DecidableEq α] {ds : List α}

def chooseBasis : List α → RProc α (List α)
  | [] => .done []
  | i::xs => (chooseBasis xs).bind fun ds =>
      if i ∈ ds then .done ds
      else (request (i::ds)).map fun k => if k == ((i::ds).length : Int) then i::ds else ds

theorem choose_run (r : List α → Int) (xs : List α) :
    (chooseBasis xs).run r = basisOf r xs := by
  unfold basisOf
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [chooseBasis,run_bind,ih,readBasis]
    by_cases m : i ∈ readBasis (askRank r) xs
    · simp only [m,ite_true,Proc.run]
    · simp only [m,ite_false,run_map,run_one,askRank]; rfl

theorem choose_calls (r : List α → Int) (xs : List α) :
    (chooseBasis xs).calls r ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih =>
    rw [chooseBasis,calls_bind]
    simp only [List.length_cons]
    split
    · rw [Proc.calls]; omega
    · rw [calls_map,calls_one]; omega

def swapsList (xs ds : List α) : List (List α) :=
  xs.flatMap fun i => xs.map fun y => i :: minus ds [y]

def testGraph (xs ds : List α) : RProc α (Link α) :=
  (collectRows [] 0 (swapsList xs ds)).map (fun f => links f ds)

theorem swaps_len (xs ds : List α) :
    (swapsList xs ds).length = xs.length * xs.length := by
  have aux (ls : List α) :
      (ls.flatMap fun i => xs.map fun y => i :: minus ds [y]).length = ls.length * xs.length := by
    induction ls with
    | nil => simp
    | cons i ls ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
        Nat.add_mul,Nat.one_mul,Nat.add_comm]
  exact aux xs

theorem graph_calls (r : List α → Int) (xs ds : List α) :
    (testGraph xs ds).calls r ≤ xs.length * xs.length := by
  rw [testGraph,calls_map,← swaps_len xs ds]
  exact collect_count _ _ _ _

variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}

variable {i y : α}

theorem sampled_swap (q : SoundRank M (labels xs) r) (s : labels ds ⊆ labels xs)
    (m : i ∈ labels xs) (p : y ∈ labels xs) :
    ((collectRows [] 0 (swapsList xs ds)).run r) (i :: minus ds [y]) =
      r (i :: minus ds [y]) := by
  have t : labels (i :: minus ds [y]) ⊆ labels xs := by rw [labels_cons,labels_minus]; sets
  have u : i :: minus ds [y] ∈ swapsList xs ds :=
    List.mem_flatMap.mpr ⟨i,m,List.mem_map.mpr ⟨y,p,rfl⟩⟩
  rw [cached_exact q (by rw [labels_nil,empty_un]; exact t) ⟨_,u,rfl⟩,
    q _ t,labels_nil,empty_un,Int.sub_zero]

theorem graph_ok (q : SoundRank M (labels xs) r) (b : Basis M (labels xs) (labels ds))
    (nd : ds.Nodup) : Graph M (labels xs) (labels ds) ((testGraph xs ds).run r) := by
  rw [testGraph,run_map]
  refine ⟨b,fun x y t => link_iff.mpr (Or.symm (link_iff.mp t)),?_,?_⟩
  · intro x y h
    rcases link_iff.mp h with ⟨p,t,_⟩|⟨p,t,_⟩
    · exact Or.inl ⟨p,t⟩
    · exact Or.inr ⟨p,t⟩
  · intro i m h
    have eq : near (links ((collectRows [] 0 (swapsList xs ds)).run r) ds) (labels xs) i =
        near (links r ds) (labels xs) i := by
      apply s_ext.mpr
      intro y
      rw [near_iff,near_iff]
      by_cases p : y ∈ labels xs
      · rw [link_iff,link_iff,sampled_swap q b.1 m p,sampled_swap q b.1 p m]
      · simp only [p,false_and]
    rw [eq]
    exact (rank_graph q b nd).fund _ m h

end Depth.Oracle.Run
