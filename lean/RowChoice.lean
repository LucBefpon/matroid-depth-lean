/-
Choose a row zero on an entire exterior by first eliminating the
exterior and then moving one surviving normalized row to the front.
Only a prescribed spanning set is searched for the new pivot.
-/
import Postorder
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

variable {L R : List (List α)} {us ds : List α} {d : Int}
variable [DecidableEq K]

def scan (G : Sheet α K) (j : Nat) : List α → Option (α × Edit K)
  | [] => none
  | x :: xs =>
    match pick x j G with
    | some p => some (x,p)
    | none => scan G j xs

theorem scan_yes {j : Nat} {p : Edit K} (a : scan G j ds = some (x,p)) :
    x ∈ labels ds ∧ Picked x j G p := by
  induction ds with
  | nil => simp [scan] at a
  | cons y ds ih =>
    rw [scan] at a
    cases h : pick y j G with
    | none =>
      rw [h] at a
      exact ⟨List.mem_cons_of_mem y (ih a).1,(ih a).2⟩
    | some q =>
      simp only [h,Option.some.injEq,Prod.mk.injEq] at a
      obtain ⟨rfl,rfl⟩ := a
      exact ⟨List.mem_cons_self,pick_success h⟩

theorem scan_none {j : Nat} (a : scan G j ds = none) (m : x ∈ labels ds) :
    ¬ Gain (G.drop j) ∅ x := by
  induction ds with
  | nil => simp at m
  | cons y ds ih =>
    rw [scan] at a
    cases h : pick y j G with
    | none =>
      rw [h] at a
      rcases List.mem_cons.mp m with rfl|k
      · exact pick_fail h
      exact ih a k
    | some q => simp [h] at a

def selectRow (G : Sheet α K) (outside ds : List α) : Option (α × Edit K) :=
  let t := eliminate G outside
  let H := t.script.run G
  (scan H t.count ds).map (fun (x,p) => (x, .seq t.script (clearPivot x H p)))

omit [DecidableEq K] in
theorem Cuts.same_rows {p : Edit K} (a : Cuts (p.run G) A H) : Cuts G A H :=
  fun v => by rw [a v,p.same]

theorem select_yes {p : Edit K} (a : selectRow G xs ds = some (x,p)) :
    x ∈ labels ds ∧ ∃ v H, p.run G = v :: H ∧ v x = 1 ∧
      Span G v ∧ Vanish v (labels xs) ∧ Cuts G {x} H := by
  obtain ⟨⟨i,q⟩,m,e⟩ := Option.map_eq_some_iff.mp a
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,rfl⟩ := e
  obtain ⟨s,r⟩ := scan_yes m
  obtain ⟨v,H,t,g,k,c⟩ := r.clear
  obtain ⟨f,h⟩ := ((elimination_ok G xs).cuts _).mp k
  exact ⟨s,v,H,t,g,f,h,c.same_rows⟩

theorem select_none (a : selectRow G xs ds = none) (b : Cuts H A G) (m : x ∈ labels ds) :
    ¬ Gain H (A ∪ labels xs) x := by
  let t := eliminate G xs
  have no : scan (t.script.run G) t.count ds = none := Option.map_eq_none_iff.mp a
  have w : ¬ Gain (t.left G) ∅ x := scan_none no m
  have c := b.join (elimination_ok G xs).cuts
  have e : Gain (t.left G) ∅ x ↔ Gain H ((A ∪ labels xs) ∪ ∅) x := c.gain
  rw [un_empty] at e
  exact mt e.mpr w

variable [Ground α]

omit [DecidableEq K] in
theorem can_gain (sp : columns G A < columns G D) :
    ∃ x, x ∈ D ∧ Gain G A x := by
  apply Classical.byContradiction
  intro no
  have t : ∀ xs : List α, labels xs ⊆ D → bill G A xs = 0 := by
    intro xs s
    have f : ∀ B, A ⊆ B → bill G B xs = 0 := by
      induction xs with
      | nil => exact fun _ _ => rfl
      | cons x xs ih =>
        intro B h
        rw [labels_cons] at s
        rw [bill,fee_no (fun z => no ⟨x,s (Or.inr rfl),z.shrink h⟩),
          ih (show labels xs ⊆ D by sets) _ (sub_trans h (sub_left _ _)),Int.zero_add]
    exact f A (sub_refl _)
  have r := columns_union G A (ordered D)
  rw [t _ (by rw [(ordered_ok D).2]; exact sub_refl _),(ordered_ok D).2] at r
  have := (columns G).mono (sub_right A D)
  omega

variable [DecidableEq α]

theorem choose_ok (r : Ready (columns H) (labels us) P (xs :: L))
    (c : Cuts H P G) (f : labels ds ⊆ labels us)
    (b : columns H (labels ds) = columns H (labels us)) :
    ∃ x p v J, selectRow G (minus us xs) ds = some (x,p) ∧ p.run G = v :: J ∧
      Vanish v (labels us \ labels xs) ∧ v x = 1 ∧ x ∈ labels ds ∧
      Cuts H (P ∪ {x}) J ∧ Ready (columns H) (labels us) (P ∪ {x}) L := by
  cases e : selectRow G (minus us xs) ds with
  | none =>
    have t := r.spare
    rw [← b,un_comm] at t
    obtain ⟨x,h,k⟩ := can_gain t
    have no := select_none e c h
    rw [labels_minus] at no
    exact False.elim (no k)
  | some pair =>
    obtain ⟨x,p⟩ := pair
    obtain ⟨m,v,J,a,vx,h,t,z⟩ := select_yes e
    rw [labels_minus] at t
    have up : Gain H P x := by
      obtain ⟨w,g⟩ := (c _).mp h
      exact ⟨v,w,g,by rw [vx]; exact Ne.symm Field.zero_ne_one⟩
    have inside : x ∈ labels xs := by
      apply Classical.byContradiction
      intro no
      have k := t ⟨f m,no⟩
      exact Field.zero_ne_one (k.symm.trans vx)
    exact ⟨x,p,v,J,rfl,a,t,vx,m,c.join z,r.advance (f m) inside (gain_iff.mp up)⟩

end Depth.Oracle.Linear
