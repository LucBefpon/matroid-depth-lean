/-
Expose a pivot below any frozen prefix, normalize the pivot row,
and clear its column everywhere below. The active remainder spans
exactly the original rows and their combinations vanishing at the pivot.
-/
import RowChanges
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

def clean (x : α) (p u : α → K) := plus u (-u x) p

def sweep (x : α) : Sheet α K → Edit K
  | [] => .stay
  | v :: G => .seq (.shear (-v x)) (.seq .swap (.seq (.rest (sweep x G)) .swap))

theorem sweep_run (x : α) (p : α → K) (G : Sheet α K) :
    (sweep x G).run (p :: G) = p :: G.map (clean x p) := by
  induction G with
  | nil => rfl
  | cons v G ih =>
    simp only [sweep,Edit.run,ih,List.map_cons,clean]

theorem clean_mem (x : α) (p : α → K) (h : p x = 1) (a : Span (p :: G) u) :
    Span (G.map (clean x p)) (clean x p u) := by
  induction a with
  | zero =>
    have e : clean x p zeroRow = zeroRow := by
      funext i
      simp only [clean,plus,zeroRow]
      grind
    rw [e]
    exact .zero
  | @row v m =>
    rcases List.mem_cons.mp m with rfl|w
    · have e : clean x v v = zeroRow := by
        funext i
        simp only [clean,plus,zeroRow,h]
        grind
      rw [e]
      exact .zero
    exact Span.row (List.mem_map.mpr ⟨_,w,rfl⟩)
  | @add u v a c b l r =>
    have e : clean x p (plus u c v) = plus (clean x p u) c (clean x p v) := by
      funext i
      simp only [clean,plus]
      grind
    rw [e]
    exact l.add c r

theorem clean_cut (x : α) (p : α → K) (h : p x = 1) (G : Sheet α K) :
    Cuts (p :: G) {x} (G.map (clean x p)) := by
  intro v
  constructor
  · intro a
    constructor
    · apply ((sweep x G).same (p :: G) v).mp
      rw [sweep_run]
      exact a.behead _
    apply a.vanish
    intro w m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    apply vanish_one.mpr
    rw [clean,plus,h]
    grind
  rintro ⟨a,z⟩
  have e : clean x p v = v := by
    funext i
    rw [clean,plus,vanish_one.mp z]
    grind
  have b := clean_mem x p h a
  rwa [e] at b

def promote (p : Edit K) : Edit K := .seq (.rest p) .swap

def pick [DecidableEq K] (x : α) : Nat → Sheet α K → Option (Edit K)
  | _, [] => none
  | j+1, _ :: G => (pick x j G).map promote
  | 0, v :: G =>
    if h : v x ≠ 0 then some (.scale (v x)⁻¹ (nz_inv h))
    else (pick x 0 G).map promote

def Picked (x : α) (j : Nat) (G : Sheet α K) (p : Edit K) : Prop :=
  ∃ u H, p.run G = u :: H ∧ Span (G.drop j) u ∧ u x = 1

theorem Picked.up {p : Edit K} {j : Nat} (a : Picked x j G p) (v : α → K) :
    ∃ u H, (promote p).run (v :: G) = u :: H ∧ Span (G.drop j) u ∧ u x = 1 := by
  obtain ⟨u,H,e,m,b⟩ := a
  exact ⟨u,v :: H,by change Edit.swap.run (v :: p.run G) = _; rw [e]; rfl,m,b⟩

variable [DecidableEq K]

theorem pick_ok (x : α) (G : Sheet α K) (j : Nat) :
    match pick x j G with
    | none => ∀ u, u ∈ G.drop j → u x = 0
    | some p => Picked x j G p := by
  induction G generalizing j with
  | nil => simp [pick]
  | cons v G ih =>
    cases j with
    | zero =>
      rw [pick]
      by_cases a : v x ≠ 0
      · rw [dite_eq_left a]
        exact ⟨_,G,rfl,(Span.row List.mem_cons_self).smul _,Field.inv_mul_cancel a⟩
      · rw [dite_eq_right a]
        have t := ih 0
        cases e : pick x 0 G with
        | none =>
          rw [e] at t
          simp only [Option.map_none,List.drop_zero,List.mem_cons] at t ⊢
          rintro u (rfl|m)
          · exact Classical.byContradiction a
          exact t u m
        | some p =>
          rw [e] at t
          change Picked x 0 G p at t
          obtain ⟨u,H,b,m,h⟩ := t.up v
          exact ⟨u,H,b,m.behead v,h⟩
    | succ j =>
      rw [pick]
      have t := ih j
      cases e : pick x j G with
      | none => rw [e] at t; exact t
      | some p =>
        rw [e] at t
        change Picked x j G p at t
        exact t.up v

theorem pick_fail {j : Nat} (no : pick x j G = none) : ¬ Gain (G.drop j) ∅ x := by
  have a := pick_ok x G j
  rw [no] at a
  rintro ⟨v,h,_,k⟩
  apply k
  exact vanish_one.mp (h.vanish (fun w m => vanish_one.mpr (a w m)))

theorem pick_success {j : Nat} {p : Edit K} (yes : pick x j G = some p) :
    Picked x j G p := by
  have a := pick_ok x G j
  rwa [yes] at a


omit [DecidableEq K] in
theorem Picked.full {j : Nat} {p : Edit K} (a : Picked x j G p) : Gain G ∅ x := by
  obtain ⟨v,H,e,_,k⟩ := a
  have h := (p.same G v).mp (Span.row (by rw [e]; exact List.mem_cons_self))
  exact ⟨v,h,Vanish.empty _,by rw [k]; exact Ne.symm Field.zero_ne_one⟩

def clearPivot (x : α) (G : Sheet α K) (p : Edit K) : Edit K :=
  .seq p (sweep x (p.run G).tail)

omit [DecidableEq K] in
theorem Picked.clear {j : Nat} {p : Edit K} (a : Picked x j G p) :
    ∃ u H, (clearPivot x G p).run G = u :: H ∧ u x = 1 ∧
      Span (G.drop j) u ∧ Cuts G {x} H := by
  obtain ⟨v,J,e,b,h⟩ := a
  refine ⟨v,J.map (clean x v),?_,h,b,?_⟩
  · rw [clearPivot,Edit.run,e,List.tail_cons,sweep_run]
  intro u
  have t := p.same G u
  rw [e] at t
  rw [← t]
  exact clean_cut x v h J u

end Depth.Oracle.Linear
