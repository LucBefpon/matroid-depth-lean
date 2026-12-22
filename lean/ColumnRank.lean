/-
The sum of the zero-one increments on a column list depends only on
its set. Submodularity is immediate from separation against larger sets.
-/
import Separation
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

open Classical in
noncomputable def fee (G : Sheet α K) (A : S α) (x : α) : Int :=
  if Gain G A x then 1 else 0

noncomputable def bill (G : Sheet α K) : S α → List α → Int
  | _, [] => 0
  | A, x :: xs => fee G A x + bill G (A ∪ {x}) xs

theorem fee_yes (a : Gain G A x) : fee G A x = 1 := by simp [fee,a]
theorem fee_no (a : ¬ Gain G A x) : fee G A x = 0 := by simp [fee,a]

theorem fee_bounds (G : Sheet α K) (A : S α) (x : α) : 0 ≤ fee G A x ∧ fee G A x ≤ 1 := by
  unfold fee
  split <;> omega

theorem fee_swap (G : Sheet α K) (A : S α) (x y : α) :
    fee G A x + fee G (A ∪ {x}) y = fee G A y + fee G (A ∪ {y}) x := by
  have x0 := fun (i : Gain G (A ∪ {y}) x) => i.shrink (sub_left _ _)
  have y0 := fun (i : Gain G (A ∪ {x}) y) => i.shrink (sub_left _ _)
  have xy := fun (i : Gain G A x) (j : Gain G (A ∪ {x}) y) => i.exchange j
  have yx := fun (i : Gain G A y) (j : Gain G (A ∪ {y}) x) => i.exchange j
  have lose : ∀ u v, ¬ Gain G A u → Gain G A v → Gain G (A ∪ {u}) v := by
    rintro u v no ⟨w,t,g,h⟩
    refine ⟨w,t,g.join (vanish_one.mpr ?_),h⟩
    exact Classical.byContradiction fun n => no ⟨w,t,g,n⟩
  unfold fee
  split <;> split <;> split <;> split <;> grind

theorem bill_bounds (G : Sheet α K) (A : S α) (xs : List α) :
    0 ≤ bill G A xs ∧ bill G A xs ≤ xs.length := by
  induction xs generalizing A with
  | nil => simp [bill]
  | cons x xs ih =>
    have := fee_bounds G A x
    have := ih (A ∪ {x})
    rw [bill,List.length_cons]
    omega

theorem bill_old (G : Sheet α K) (s : labels xs ⊆ A) : bill G A xs = 0 := by
  induction xs generalizing A with
  | nil => rfl
  | cons x xs ih =>
    rw [labels_cons] at s
    rw [bill,fee_no (fun h => h.outside (s (Or.inr rfl))),
        ih (show labels xs ⊆ A ∪ {x} by sets),Int.zero_add]

theorem bill_slide (G : Sheet α K) (A : S α) (xs : List α) (x : α) :
    bill G A xs + fee G (A ∪ labels xs) x = fee G A x + bill G (A ∪ {x}) xs := by
  induction xs generalizing A with
  | nil => simp [bill]
  | cons y xs ih =>
    have eq : A ∪ labels (y :: xs) = (A ∪ {y}) ∪ labels xs := by rw [labels_cons]; sets
    rw [eq,bill,bill,show A ∪ {x} ∪ {y} = A ∪ {y} ∪ {x} by sets]
    have := ih (A ∪ {y})
    have := fee_swap G A x y
    omega

theorem bill_change (G : Sheet α K) (A : S α) (xs ys : List α) :
    bill G A xs + bill G (A ∪ labels xs) ys =
      bill G A ys + bill G (A ∪ labels ys) xs := by
  induction ys generalizing A with
  | nil => simp [bill]
  | cons y ys ih =>
    have eq : A ∪ labels (y :: ys) = (A ∪ {y}) ∪ labels ys := by rw [labels_cons]; sets
    rw [eq,bill,bill,show A ∪ labels xs ∪ {y} = A ∪ {y} ∪ labels xs by sets]
    have := ih (A ∪ {y})
    have := bill_slide G A xs y
    omega

theorem bill_set (G : Sheet α K) (A : S α) (e : labels xs = labels ys) :
    bill G A xs = bill G A ys := by
  have t := bill_change G A xs ys
  rw [bill_old G (show labels ys ⊆ A ∪ labels xs by rw [e]; exact sub_right _ _),
    bill_old G (show labels xs ⊆ A ∪ labels ys by rw [e]; exact sub_right _ _)] at t
  omega

theorem bill_anti (G : Sheet α K) (s : A ⊆ B) (xs : List α) :
    bill G B xs ≤ bill G A xs := by
  induction xs generalizing A B with
  | nil => simp [bill]
  | cons x xs ih =>
    have := ih (show A ∪ {x} ⊆ B ∪ {x} by sets)
    have g : Gain G B x → Gain G A x := fun a => a.shrink s
    rw [bill,bill]
    unfold fee
    split <;> split <;> grind


variable [Ground α]

noncomputable def ordered (A : S α) : List α := Classical.choose (Ground.enumerate A)

theorem ordered_ok (A : S α) : (ordered A).Nodup ∧ labels (ordered A) = A :=
  ⟨(Classical.choose_spec (Ground.enumerate A)).1,
    labels_of (Classical.choose_spec (Ground.enumerate A)).2⟩

noncomputable def value (G : Sheet α K) (A : S α) : Int := bill G ∅ (ordered A)

theorem value_labels (G : Sheet α K) (xs : List α) :
    value G (labels xs) = bill G ∅ xs :=
  bill_set G ∅ (ordered_ok (labels xs)).2

theorem value_union (G : Sheet α K) (A : S α) (xs : List α) :
    value G (A ∪ labels xs) = value G A + bill G A xs := by
  have app : ∀ B, ∀ ys : List α, bill G B (ys ++ xs) =
      bill G B ys + bill G (B ∪ labels ys) xs := by
    intro B ys
    induction ys generalizing B with
    | nil => simp [bill]
    | cons y ys ih =>
      have eq : B ∪ labels (y :: ys) = (B ∪ {y}) ∪ labels ys := by rw [labels_cons]; sets
      rw [List.cons_append,bill,ih,bill,eq]
      omega
  have a := ordered_ok A
  have id : labels (ordered A ++ xs) = A ∪ labels xs := by rw [labels_append,a.2]
  rw [← id,value_labels,app,a.2,empty_un]
  rfl

noncomputable def columns (G : Sheet α K) : Mat α where
  r := value G
  zero := by rw [show (∅ : S α) = labels [] by simp,value_labels]; rfl
  mono := by
    intro X Y s
    have t := value_union G X (ordered Y)
    rw [(ordered_ok Y).2,un_of_sub s] at t
    have := bill_bounds G X (ordered Y)
    omega
  card := by
    intro X
    have e := labels_count (ordered_ok X).1
    rw [(ordered_ok X).2] at e
    unfold value
    have := bill_bounds G ∅ (ordered X)
    omega
  sm := by
    intro X Y
    have t := value_union G X (ordered Y)
    have u := value_union G (X ∩ Y) (ordered Y)
    rw [(ordered_ok Y).2] at t u
    rw [show (X ∩ Y) ∪ Y = Y by sets] at u
    have := bill_anti G (show X ∩ Y ⊆ X by sets) (ordered Y)
    omega

theorem columns_labels (G : Sheet α K) (xs : List α) :
    columns G (labels xs) = bill G ∅ xs := value_labels G xs

theorem columns_union (G : Sheet α K) (A : S α) (xs : List α) :
    columns G (A ∪ labels xs) = columns G A + bill G A xs := value_union G A xs

theorem columns_one (G : Sheet α K) (A : S α) (x : α) :
    columns G (A ∪ {x}) = columns G A + fee G A x := by
  have t := columns_union G A [x]
  rwa [labels_single,bill,bill,Int.add_zero] at t

theorem gain_iff : Gain G A x ↔ columns G A < columns G (A ∪ {x}) := by
  rw [columns_one]
  unfold fee
  split <;> simp_all <;> omega

omit [Ground α] in
theorem Cuts.bill_eq (a : Cuts G A H) (xs : List α) (B : S α) :
    bill H B xs = bill G (A ∪ B) xs := by
  induction xs generalizing B with
  | nil => rfl
  | cons x xs ih =>
    have f : fee H B x = fee G (A ∪ B) x := by
      have eq : Gain H B x ↔ Gain G (A ∪ B) x := a.gain
      by_cases p : Gain H B x
      · rw [fee_yes p,fee_yes (eq.mp p)]
      rw [fee_no p,fee_no (mt eq.mpr p)]
    rw [bill,bill,f,ih,un_assoc]

theorem Cuts.rank (a : Cuts G A H) (B : S α) :
    columns H B = columns G (A ∪ B) - columns G A := by
  have e := columns_union G A (ordered B)
  rw [(ordered_ok B).2] at e
  rw [e]
  change bill H ∅ (ordered B) = _
  rw [a.bill_eq,un_empty]
  omega

end Depth.Oracle.Linear
