/-
Order the returned scopes from leaves upwards. Previous pivots occupy
no more than the available capacity of any remaining branch.
-/
import RowForests
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

variable {L R : List (List α)} {us : List α} {d : Int}

def Earlier (L : List (List α)) :=
  L.Pairwise (fun xs ys => Hit (labels xs) (labels ys) → labels xs ⊆ labels ys)

def first [DecidableEq α] (us xs ys : List α) : Bool :=
  decide ((meet us xs).length ≤ (meet us ys).length)

def postorder [DecidableEq α] (us : List α) (L : List (List α)) :=
  L.mergeSort (first us)

theorem use_perm (Y : S α) (a : L.Perm R) : useCount Y L = useCount Y R := by
  induction a with
  | nil => rfl
  | cons x _ ih => rw [useCount,useCount,ih]
  | swap x y L =>
    simp only [useCount]
    omega
  | trans _ _ ih ik => exact ih.trans ik

theorem use_le (Y : S α) (L : List (List α)) : useCount Y L ≤ L.length := by
  induction L with
  | nil => simp [useCount]
  | cons x L ih =>
    rw [useCount,List.length_cons]
    split <;> omega

theorem use_none (Y : S α) (k : Nat) : useCount Y (List.replicate k []) = 0 :=
  use_replicate_miss k (by rw [labels_nil]; sets)

theorem rows_perm (a : L.Perm R) (p : Rows E R) : Rows E L :=
  ⟨fun _ m => p.sub (a.subset m),fun _ m _ n => p.laminar (a.subset m) (a.subset n)⟩

theorem more_blanks (p : Rows E L) (k : Nat) : Rows E (L ++ List.replicate k []) := by
  constructor
  · intro xs m
    rcases List.mem_append.mp m with h|h
    · exact p.sub h
    rw [(List.mem_replicate.mp h).2,labels_nil]
    exact empty_sub _
  intro a m b n
  rcases List.mem_append.mp m with h|h
  · rcases List.mem_append.mp n with t|t
    · exact p.laminar h t
    rw [(List.mem_replicate.mp t).2,labels_nil]
    exact fun _ => Or.inr (empty_sub _)
  rw [(List.mem_replicate.mp h).2,labels_nil]
  exact fun _ => Or.inl (empty_sub _)

variable [Ground α] {M : Mat α} {out : Answer α}

theorem sorted_first [DecidableEq α] (p : Rows (labels us) L) (nd : us.Nodup) :
    Earlier (postorder us L) := by
  have tr : ∀ a b c, first us a b = true → first us b c = true → first us a c = true := by
    simp only [first,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have tt : ∀ a b, (first us a b || first us b a) = true := by
    intro a b
    simp [first]
    omega
  have ord := List.pairwise_mergeSort tr tt L
  have r := rows_perm (List.mergeSort_perm L (first us)) p
  have size : ∀ a, a ∈ postorder us L → n (labels a) = (meet us a).length := by
    intro a m
    have z := labels_count (meet_nd a nd)
    rw [labels_meet,show labels us ∩ labels a = labels a from sub_anti (by sets)
      (by have := r.sub m; sets)] at z
    exact z
  refine List.Pairwise.imp_of_mem ?_ ord
  intro a b m n le hit
  rcases r.laminar m n hit with s|s
  · exact s
  have lt : (meet us a).length ≤ (meet us b).length := of_decide_eq_true le
  have eq := eq_of_card s (by rw [size a m,size b n]; omega)
  rw [eq]
  exact sub_refl _

structure Ready (M : Mat α) (E P : S α) (L : List (List α)) : Prop where
  inside : P ⊆ E
  rank : M P + (L.length : Int) = M E
  order : Earlier L
  room : ∀ ys, ys ∈ L → M ((E \ labels ys) ∪ P) + (L.length : Int) ≤
      M E + useCount (E \ labels ys) L

theorem start [DecidableEq α] (c : Realizes M (labels us) out) (nd : us.Nodup) :
    Ready M (labels us) ∅ (postorder us out.rows) := by
  have t : (postorder us out.rows).Perm out.rows := List.mergeSort_perm _ _
  refine ⟨empty_sub _,by rw [M.zero,t.length_eq,c.length,Int.zero_add],sorted_first c.sets nd,?_⟩
  intro ys _
  rw [un_empty,t.length_eq,c.length,use_perm _ t]
  have := c.union _ (sub_sd (labels us) (labels ys))
  omega

theorem Ready.spare (r : Ready M E P (xs :: L)) : M ((E \ labels xs) ∪ P) < M E := by
  have v := r.room xs List.mem_cons_self
  have n : ¬ Hit (E \ labels xs) (labels xs) := by sets
  rw [List.length_cons,useCount,ite_eq_right n] at v
  have := use_le (E \ labels xs) L
  omega

theorem Ready.advance (r : Ready M E P (xs :: L)) (m : x ∈ E) (k : x ∈ labels xs)
    (up : M P < M (P ∪ {x})) : Ready M E (P ∪ {x}) L := by
  obtain ⟨a,b⟩ := List.pairwise_cons.mp r.order
  refine ⟨un_sub r.inside (one_sub m),?_,b,?_⟩
  · have t := r.rank
    have c := M.subadd P {x}
    have z := M.card {x}
    rw [n_one] at z
    rw [List.length_cons] at t
    omega
  intro ys n
  have t := r.room ys (List.mem_cons_of_mem xs n)
  rw [List.length_cons,useCount] at t
  rw [← un_assoc]
  split at t
  · rename_i hit
    have dis : x ∉ labels ys := by
      intro y
      have s := a ys n ⟨x,k,y⟩
      obtain ⟨i,p,q⟩ := hit
      exact p.2 (s q)
    rw [un_of_sub' (show {x} ⊆ E \ labels ys ∪ P from one_sub (Or.inl ⟨m,dis⟩))]
    omega
  · have c := M.subadd (E \ labels ys ∪ P) {x}
    have z := M.card {x}
    rw [n_one] at z
    omega

end Depth.Oracle.Linear
