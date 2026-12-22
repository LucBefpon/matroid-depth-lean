/-
Column elimination with a reversible row script. Only the input rows,
labels and exact field operations are used by the executable parts.
-/
import Pivots
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

structure Reduction (K : Type) [Field K] where
  count : Nat
  script : Edit K

def Reduction.left (t : Reduction K) (G : Sheet α K) :=
  (t.script.run G).drop t.count

def nonePort (K : Type) [Field K] : Reduction K := ⟨0, .stay⟩

def restore (p : Edit K) (t : Reduction K) : Reduction K :=
  ⟨t.count+1,.seq p (.rest t.script)⟩

variable [DecidableEq K]

def eliminate (G : Sheet α K) : List α → Reduction K
  | [] => nonePort K
  | x :: xs =>
    match pick x 0 G with
    | none => eliminate G xs
    | some p =>
      let q := clearPivot x G p
      restore q (eliminate (q.run G).tail xs)

def test (G : Sheet α K) (xs : List α) : Bool :=
  (eliminate G xs).count == xs.length

omit [DecidableEq K] in
theorem Cuts.shift (a : Cuts G {x} H) (xs : List α) : bill H ∅ xs = bill G {x} xs := by
  rw [a.bill_eq,un_empty]

omit [DecidableEq K] in
theorem no_cut (a : ¬ Gain G ∅ x) : Cuts G {x} G := by
  intro u
  refine ⟨fun m => ⟨m,vanish_one.mpr ?_⟩,fun m => m.1⟩
  exact Classical.byContradiction fun p => a ⟨u,m,Vanish.empty _,p⟩

structure Right (G : Sheet α K) (xs : List α) (t : Reduction K) : Prop where
  fits : t.count ≤ G.length
  amount : (t.count : Int) = bill G ∅ xs
  cuts : Cuts G (labels xs) (t.left G)

omit [DecidableEq K] in
theorem Right.shift {t : Reduction K} (b : Right H xs t)
    (p : Edit K) (e : p.run G = u :: H) (a : Gain G ∅ x) (c : Cuts G {x} H) :
    Right G (x :: xs) (restore p t) := by
  constructor
  · have f := p.length G
    rw [e,List.length_cons] at f
    have := b.fits
    change t.count+1 ≤ G.length
    omega
  · change ((t.count+1 : Nat) : Int) = _
    rw [bill,fee_yes a,empty_un,← c.shift,← b.amount]
    omega
  · have g : (restore p t).left G = t.left H := by
      simp [Reduction.left,restore,Edit.run,e]
    rw [g,labels_cons,un_comm]
    exact c.join b.cuts

theorem elimination_ok (G : Sheet α K) (xs : List α) : Right G xs (eliminate G xs) := by
  induction xs generalizing G with
  | nil =>
    rw [eliminate]
    exact ⟨Nat.zero_le _,rfl,by rw [labels_nil]; exact Cuts.initial G⟩
  | cons x xs ih =>
    rw [eliminate]
    cases eq : pick x 0 G with
    | none =>
      have a := pick_fail eq
      rw [List.drop_zero] at a
      have c := no_cut a
      refine ⟨(ih G).fits,?_,?_⟩
      · rw [bill,fee_no a,empty_un,Int.zero_add,← c.shift]
        exact (ih G).amount
      · rw [labels_cons,un_comm]
        exact c.join (ih G).cuts
    | some p =>
      have a := pick_success eq
      obtain ⟨v,H,e,_,_,k⟩ := a.clear
      change Right G _ (restore _ (eliminate ((clearPivot x G p).run G).tail _))
      rw [e,List.tail_cons]
      exact (ih H).shift _ e a.full k

variable [Ground α]

theorem elimination_count (G : Sheet α K) (xs : List α) :
    ((eliminate G xs).count : Int) = columns G (labels xs) := by
  rw [columns_labels]
  exact (elimination_ok G xs).amount

omit [DecidableEq K] in
theorem row_bound (G : Sheet α K) (X : S α) : columns G X ≤ G.length := by
  classical
  have le := (elimination_ok G (ordered X)).fits
  have e := elimination_count G (ordered X)
  rw [(ordered_ok X).2] at e
  omega

theorem sound (G : Sheet α K) (E : S α) : SoundTest (columns G) E (test G) := by
  intro xs nd _
  rw [test,beq_iff_eq,Indep,labels_count nd,← elimination_count]
  omega

end Depth.Oracle.Linear
