/-
Column independence in its usual sense. The argument computes with
linear combinations in the rows and makes no duality assumption.
-/
import Interpolation
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

def weigh (xs : List α) (c u : α → K) : K :=
  match xs with
  | [] => 0
  | x :: ys => c x * u x + weigh ys c u

def Free (G : Sheet α K) (xs : List α) : Prop :=
  ∀ c : α → K, (∀ u, u ∈ G → weigh xs c u = 0) → ∀ x, x ∈ xs → c x = 0

theorem weigh_change (h : Agrees (labels xs) u v) (w : α → K) :
    weigh xs u w = weigh xs v w := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [labels_cons] at h
    rw [weigh,weigh,h (show x ∈ labels xs ∪ {x} from Or.inr rfl),ih (h.shrink (sub_left _ _))]

theorem weigh_zero (a : Vanish v (labels xs)) (u : α → K) : weigh xs u v = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [labels_cons] at a
    rw [weigh,a (show x ∈ labels xs ∪ {x} from Or.inr rfl),ih (a.shrink (sub_left _ _))]
    grind

theorem weigh_at (s : xs.Nodup) (m : x ∈ xs) (d : v x = 1)
    (q : ∀ z, z ∈ xs → z ≠ x → v z = 0) (u : α → K) : weigh xs u v = u x := by
  induction xs with
  | nil => simp at m
  | cons y ys ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp s
    rw [weigh]
    by_cases w : y = x
    · subst y
      have miss : Vanish v (labels ys) := by
        intro z h
        exact q _ (List.mem_cons_of_mem x h) (by rintro rfl; exact no h)
      rw [d,weigh_zero miss]
      grind
    have mx := (List.mem_cons.mp m).resolve_left (Ne.symm w)
    rw [q y List.mem_cons_self w,ih nd mx (fun z h => q z (List.mem_cons_of_mem y h))]
    grind

theorem weigh_add (xs : List α) (c u v : α → K) (k : K) :
    weigh xs c (plus u k v) = weigh xs c u + k * weigh xs c v := by
  induction xs with
  | nil => simp only [weigh]; grind
  | cons x xs ih =>
    rw [weigh,ih,weigh,weigh,plus]
    grind

theorem Span.weigh_zero {c : α → K} (a : Span G u)
    (h : ∀ v, v ∈ G → weigh xs c v = 0) : weigh xs c u = 0 := by
  induction a with
  | zero => exact Depth.Oracle.Linear.weigh_zero (v := zeroRow) (fun _ _ => rfl) _
  | row m => exact h _ m
  | add _ k _ l r => rw [weigh_add,l,r]; grind

def Functional (f : (α → K) → K) :=
  ∀ u k v, f (plus u k v) = f u + k * f v

theorem represent [DecidableEq α] (s : xs.Nodup) (f : (α → K) → K)
    (lin : Functional f) (h : ∀ v, Span G v → Vanish v (labels xs) → f v = 0) :
    ∃ c, ∀ v, Span G v → weigh xs c v = f v := by
  induction xs generalizing f with
  | nil =>
    refine ⟨zeroRow,fun v a => ?_⟩
    rw [h v a (by rw [labels_nil]; exact Vanish.empty _),weigh]
  | cons x xs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp s
    rw [labels_cons] at h
    have fix : ∃ k, ∀ v, Span G v → Vanish v (labels xs) → f v - k * v x = 0 := by
      by_cases a : Gain G (labels xs) x
      · obtain ⟨u,b,z,g⟩ := a.unit
        refine ⟨f u,?_⟩
        intro v q e
        have t := h (plus v (-v x) u) (q.add _ b)
          ((e.add _ z).join (vanish_one.mpr (by rw [plus,g]; grind)))
        rw [lin] at t
        grind
      refine ⟨0,?_⟩
      intro v q e
      have b : v x = 0 := Classical.byContradiction fun n => a ⟨v,q,e,n⟩
      rw [h _ q (e.join (vanish_one.mpr b))]
      grind
    obtain ⟨k,fix⟩ := fix
    have lin' : Functional (fun v => f v - k * v x) := by
      intro v a u
      simp only [lin v a u,plus]
      grind
    obtain ⟨c,p⟩ := ih nd _ lin' fix
    let d := fun y => if y = x then k else c y
    have eq : Agrees (labels xs) d c := by
      intro y m
      have no : y ≠ x := by rintro rfl; exact fresh m
      simp [d,no]
    refine ⟨d,?_⟩
    intro v a
    rw [weigh,weigh_change eq,p _ a,show d x = k by simp [d]]
    grind


theorem Free.cons (a : Free G (x :: xs)) (s : (x :: xs).Nodup) :
    Free G xs ∧ Gain G (labels xs) x := by
  classical
  obtain ⟨fresh,nd⟩ := List.nodup_cons.mp s
  have fix (c : α → K) (k : K) : ∃ d, d x = k ∧ Agrees (labels xs) d c := by
    refine ⟨fun y => if y = x then k else c y,by simp,?_⟩
    intro y m
    have no : y ≠ x := by rintro rfl; exact fresh m
    simp [no]
  constructor
  · intro c h y m
    obtain ⟨d,e,p⟩ := fix c 0
    rw [← p m]
    apply a _ _ y (List.mem_cons_of_mem x m)
    intro v b
    rw [weigh,e,weigh_change p,h _ b]
    grind
  apply Classical.byContradiction
  intro no
  obtain ⟨c,g⟩ := represent (G := G) nd (fun v => v x) (fun _ _ _ => rfl)
    (fun v b t => Classical.byContradiction fun n => no ⟨v,b,t,n⟩)
  obtain ⟨d,e,p⟩ := fix c (-1)
  have k := a d (fun v b => by
    rw [weigh,e,weigh_change p,g _ (Span.row b)]
    grind) x List.mem_cons_self
  have := Field.zero_ne_one (α := K)
  grind

variable [Ground α]

theorem free_iff (s : xs.Nodup) : Free G xs ↔ Indep (columns G) (labels xs) := by
  constructor
  · induction xs with
    | nil => rw [labels_nil]; exact fun _ => Indep.empty _
    | cons x xs ih =>
      intro a
      obtain ⟨f,g⟩ := a.cons s
      rw [labels_cons]
      exact (ih (List.nodup_cons.mp s).2 f).augment (gain_iff.mp g)
  classical
  intro i c h y m
  let f : α → K := fun z => if z = y then 1 else 0
  obtain ⟨v,b,k⟩ := independent_iff.mp i f
  have p : v y = 1 := by rw [← k m]; simp [f]
  have t : ∀ z, z ∈ xs → z ≠ y → v z = 0 := by
    intro z n ne
    rw [← k n]
    simp [f,ne]
  rw [← weigh_at s m p t c]
  exact b.weigh_zero h

omit [Ground α] in
theorem test_free [DecidableEq K] (s : xs.Nodup) :
    test G xs = true ↔ Free G xs := by
  -- The ambient label type need not be finite for computation. Use the
  -- list version by separating into free implication and interpolation.
  classical
  have a : Free G xs → bill G ∅ xs = xs.length := by
    induction xs with
    | nil => exact fun _ => rfl
    | cons x xs ih =>
      intro f
      obtain ⟨b,g⟩ := f.cons s
      have t := bill_slide G ∅ xs x
      rw [empty_un,fee_yes g] at t
      rw [bill,List.length_cons,ih (List.nodup_cons.mp s).2 b] at *
      omega
  constructor
  · intro h
    have e := (elimination_ok G xs).amount
    rw [test,beq_iff_eq] at h
    rw [h] at e
    have add : ∀ y, y ∈ xs → Gain G (labels xs \ {y}) y := by
      intro y m
      obtain ⟨l,r,eq⟩ := List.append_of_mem m
      subst xs
      have p := List.nodup_append.mp s
      have ne : y ∉ l := fun i => p.2.2 _ i _ List.mem_cons_self rfl
      have nr := (List.nodup_cons.mp p.2.1).1
      have er : labels (l ++ y :: r) \ {y} = labels (l ++ r) := by
        rw [labels_append,labels_append,labels_cons]
        have lt : y ∉ labels l := ne
        have rt : y ∉ labels r := nr
        sets
      rw [er]
      have u := bill_set G ∅ (xs := l ++ y :: r) (ys := y :: (l ++ r))
        (by rw [labels_cons,labels_append,labels_append,labels_cons]; sets)
      have t := bill_slide G ∅ (l ++ r) y
      rw [empty_un] at t
      rw [bill] at u
      have := (bill_bounds G ∅ (l ++ r)).2
      apply Classical.byContradiction
      intro no
      rw [fee_no no] at t
      simp only [List.length_append,List.length_cons] at e this
      omega
    intro c b y m
    obtain ⟨v,d,p,k⟩ := (add y m).unit
    rw [← weigh_at s m k (fun z w ne => p ⟨w,ne⟩) c]
    exact d.weigh_zero b
  intro f
  rw [test,beq_iff_eq]
  have e := (elimination_ok G xs).amount
  rw [a f] at e
  omega

end Depth.Oracle.Linear
