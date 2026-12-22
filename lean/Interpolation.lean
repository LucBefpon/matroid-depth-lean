/-
Containment of row spaces on a label set implies domination of every
rank increment there. Equality of total ranks then implies equality of
row spaces. A set is independent exactly when all its values interpolate.
-/
import Elimination
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

def Agrees (E : S α) (u v : α → K) := ∀ ⦃x⦄, x ∈ E → u x = v x
def Within (E : S α) (G H : Sheet α K) :=
  ∀ ⦃u⦄, Span G u → ∃ v, Span H v ∧ Agrees E u v

omit [Field K] in
theorem Agrees.shrink (a : Agrees E u v) (s : A ⊆ E) : Agrees A u v := fun _ m => a (s m)

omit [Field K] in
theorem Agrees.refl (E : S α) (v : α → K) : Agrees E v v := fun _ _ => rfl

theorem Within.refl (E : S α) (G : Sheet α K) : Within E G G :=
  fun _ m => ⟨_,m,Agrees.refl _ _⟩

theorem Within.shrink (a : Within E G H) (s : A ⊆ E) : Within A G H := by
  intro u m
  obtain ⟨v,h,f⟩ := a m
  exact ⟨v,h,f.shrink s⟩

theorem Within.join (a : Within E G H) (b : Within E H J) : Within E G J := by
  intro u m
  obtain ⟨v,h,f⟩ := a m
  obtain ⟨w,g,k⟩ := b h
  exact ⟨w,g,fun _ t => (f t).trans (k t)⟩

theorem Within.of_rows (a : ∀ u, u ∈ G → ∃ v, Span H v ∧ Agrees E u v) : Within E G H := by
  intro v m
  induction m with
  | zero => exact ⟨_,.zero,Agrees.refl _ _⟩
  | row mem => exact a _ mem
  | @add u v _ c _ l r =>
    obtain ⟨w,h,f⟩ := l
    obtain ⟨z,g,k⟩ := r
    exact ⟨_,h.add c g,fun _ t => by rw [plus,plus,f t,k t]⟩

theorem Within.cons (a : Within E G H) (v : α → K) : Within E (v :: G) (v :: H) := by
  refine .of_rows ?_
  intro w m
  rcases List.mem_cons.mp m with rfl|p
  · exact ⟨_,Span.row List.mem_cons_self,Agrees.refl _ _⟩
  obtain ⟨z,h,g⟩ := a (Span.row p)
  exact ⟨z,h.behead v,g⟩

theorem Within.tail (E : S α) (G : Sheet α K) (v : α → K) : Within E G (v :: G) :=
  fun _ s => ⟨_,s.behead _,Agrees.refl _ _⟩

theorem Within.fee_le (a : Within E G H) (s : A ⊆ E) (m : x ∈ E) :
    fee G A x ≤ fee H A x := by
  by_cases b : Gain G A x
  · have p : Gain H A x := by
      obtain ⟨u,h,g,k⟩ := b
      obtain ⟨v,f,r⟩ := a h
      exact ⟨v,f,fun i y => (r (s y)).symm.trans (g y),by rwa [← r m]⟩
    rw [fee_yes b,fee_yes p]
    exact Int.le_refl _
  rw [fee_no b]
  exact (fee_bounds _ _ _).1

theorem Within.prices (a : Within E G H) (s : A ⊆ E) (t : labels xs ⊆ E) :
    bill G A xs ≤ bill H A xs := by
  induction xs generalizing A with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [labels_cons] at t
    have up := a.fee_le s (show x ∈ E from t (Or.inr rfl))
    have nxt := ih (show A ∪ {x} ⊆ E by sets) (show labels xs ⊆ E by sets)
    rw [bill,bill]
    omega

variable [Ground α]

theorem Within.ranks (a : Within E G H) (s : A ⊆ E) :
    columns G A ≤ columns H A :=
  a.prices (empty_sub E) (xs := ordered A) (by rwa [(ordered_ok A).2])

theorem Within.same (a : Within E G H) (e : columns G E = columns H E) :
    EqOn (columns G) (columns H) E := by
  intro X s
  have g := a.prices s (xs := ordered E) (by rw [(ordered_ok E).2]; exact sub_refl _)
  have t := columns_union G X (ordered E)
  have u := columns_union H X (ordered E)
  rw [(ordered_ok E).2,un_of_sub s] at t u
  have := a.ranks s
  omega

omit [Ground α] in
theorem interpolate (u : α → K) (s : labels xs ⊆ E)
    (lift : ∀ A, A ⊆ E → ∀ x, x ∈ E → ∀ v, Span G v →
      Agrees A u v → u x ≠ v x → Gain G A x) :
    ∃ v, Span G v ∧ Agrees (labels xs) u v := by
  induction xs with
  | nil => exact ⟨_,.zero,by simp [Agrees]⟩
  | cons x xs ih =>
    rw [labels_cons] at s ⊢
    have t : labels xs ⊆ E := by sets
    obtain ⟨v,h,g⟩ := ih t
    by_cases b : u x = v x
    · exact ⟨v,h,fun i m => by
        rcases m with p | p
        · exact g p
        rwa [mem_one.mp p]⟩
    obtain ⟨w,a,f,k⟩ := (lift _ t x (s (Or.inr rfl)) _ h g b).unit
    refine ⟨_,h.add (u x - v x) a,?_⟩
    intro i m
    rw [plus]
    rcases m with p | p
    · rw [g p,f p]
      grind
    rw [mem_one.mp p,k]
    grind

theorem Within.reverse (a : Within E G H) (e : columns G E = columns H E) : Within E H G := by
  intro u h
  have p := a.same e
  have t := (ordered_ok E).2
  rw [← t]
  refine interpolate _ (show labels (ordered E) ⊆ E by rw [t]; exact sub_refl _) ?_
  intro A s x m v b g d
  obtain ⟨w,f,k⟩ := a b
  have up : Gain H A x := by
    refine ⟨_,h.add (-1) f,?_,?_⟩
    · intro i z
      rw [plus,g z,k (s z)]
      grind
    rw [plus,← k m]
    grind
  rw [gain_iff,p s,p (un_sub s (one_sub m))]
  exact gain_iff.mp up


theorem independent_iff : Indep (columns G) E ↔
    ∀ u, ∃ v, Span G v ∧ Agrees E u v := by
  constructor
  · intro ind u
    have t := (ordered_ok E).2
    rw [← t]
    refine interpolate _ (show labels (ordered E) ⊆ E by rw [t]; exact sub_refl _) ?_
    intro A s x m v _ g d
    have fresh : x ∉ A := fun z => d (g z)
    have lo := ind.sub s
    have hi := ind.sub (un_sub s (one_sub m))
    unfold Indep at lo hi
    rw [(show Disj A {x} by sets).add,n_one] at hi
    exact gain_iff.mpr (by omega)
  intro full
  obtain ⟨B,s,i,b⟩ := basis (columns G) E
  have eq : B = E := by
    apply sub_anti s
    intro x m
    apply Classical.byContradiction
    intro no
    classical
    let f : α → K := fun y => if y = x then 1 else 0
    obtain ⟨v,h,g⟩ := full f
    have r : Gain G B x := by
      refine ⟨v,h,?_,?_⟩
      · intro y a
        have ne : y ≠ x := by rintro rfl; exact no a
        rw [← g (s a)]
        simp [f,ne]
      rw [← g m]
      simp only [f,ite_eq_left (Eq.refl x)]
      exact Ne.symm Field.zero_ne_one
    have up := gain_iff.mp r
    have := (columns G).mono (un_sub s (one_sub m))
    omega
  rwa [← eq]

theorem test_iff [DecidableEq K] (G : Sheet α K) (s : xs.Nodup) :
    test G xs = true ↔ ∀ u, ∃ v, Span G v ∧ Agrees (labels xs) u v :=
  (sound G _ xs s (sub_refl _)).trans independent_iff

end Depth.Oracle.Linear
