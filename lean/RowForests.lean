/-
A competing presentation may have many redundant rows. Extract a
sublist that covers all ranks and has size exactly the column rank.
-/
import ColumnRelations
import Serialize
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

variable {L R : List (List α)} {d : Int}

inductive Fits (E : S α) : Sheet α K → List (List α) → Prop where
  | nil : Fits E [] []
  | cons {u : α → K} {xs : List α} {G : Sheet α K} {L : List (List α)}
      (zero : Vanish u (E \ labels xs)) (later : Fits E G L) :
      Fits E (u :: G) (xs :: L)

structure Forest (G : Sheet α K) (E : S α) (L : List (List α)) (d : Int) : Prop where
  fits : Fits E G L
  sets : Rows E L
  nonneg : 0 ≤ d
  short : ∀ x, x ∈ E → useCount {x} L ≤ d

theorem Fits.length (p : Fits E G L) : G.length = L.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem Fits.cover (p : Fits E G L) (s : X ⊆ E) :
    ∃ J, Within X G J ∧ (J.length : Int) = useCount X L := by
  induction p with
  | nil => exact ⟨_,.refl _ _,rfl⟩
  | @cons v xs G L z _ ih =>
    obtain ⟨J,j,e⟩ := ih
    rw [useCount]
    split
    · exact ⟨_,j.cons v,by rw [List.length_cons]; omega⟩
    · rename_i no
      refine ⟨J,Within.of_rows ?_,by omega⟩
      intro u m
      rcases List.mem_cons.mp m with rfl|t
      · exact ⟨_,.zero,fun x b => z ⟨s b,fun c => no ⟨x,b,c⟩⟩⟩
      exact j (.row t)

omit [Field K] in
theorem use_sub (X : S α) (a : L.Sublist R) : useCount X L ≤ useCount X R := by
  induction a with
  | slnil => exact Int.le_refl _
  | cons _ _ ih => rw [useCount]; split <;> omega
  | cons_cons _ _ ih => rw [useCount,useCount]; omega

variable [Ground α] {M : Mat α}

theorem Fits.ranks (p : Fits E G L) (s : X ⊆ E) : columns G X ≤ useCount X L := by
  obtain ⟨J,q,e⟩ := p.cover s
  have := q.ranks (sub_refl _)
  have := row_bound J X
  omega

theorem Fits.compress (p : Fits E G L) :
    ∃ J R, R.Sublist L ∧ Fits E J R ∧ Within E G J ∧ Within E J G ∧
      (R.length : Int) ≤ columns G E := by
  induction p with
  | nil => exact ⟨[],[],.slnil,.nil,.refl _ _,.refl _ _,(columns _).nonneg E⟩
  | @cons v xs G L z _ ih =>
    obtain ⟨J,R,sub,b,h,k,n⟩ := ih
    have f := Within.tail E J v
    have r := k.cons v
    have up := r.ranks (sub_refl _)
    have old := h.ranks (sub_refl _)
    by_cases eq : columns J E = columns (v :: J) E
    · exact ⟨J,R,sub.cons xs,b,(h.cons v).join (f.reverse eq),f.join r,by omega⟩
    have t := f.ranks (sub_refl _)
    exact ⟨v :: J,xs :: R,sub.cons_cons xs,.cons z b,h.cons v,r,
      by rw [List.length_cons]; omega⟩

omit [Field K] in
theorem tree_of_rows (w : Rows E L) (len : (L.length : Int) = M E)
    (cost : ∀ X, X ⊆ E → M X ≤ useCount X L) (h : 0 ≤ d)
    (short : ∀ x, x ∈ E → useCount {x} L ≤ d) : HasTree M E d := by
  obtain ⟨R,F,_,numb⟩ := numbering (Int.le_trans (Int.le_of_eq len) (M.card E))
  have l := numb.count.trans len
  refine ⟨R,F,⟨?_,l,share_of_cover l (fun Y s => ?_)⟩,⟨h,?_⟩⟩
  · intro i a j b
    obtain ⟨xs,p,e⟩ := numb.find a
    obtain ⟨ys,q,f⟩ := numb.find b
    rw [e,f]
    exact w.laminar p q
  · rw [numb.paths_eq]
    exact cost _ s
  · intro i m
    rw [show above R F {i} = paths R F {i} by scopes,numb.paths_eq]
    exact short _ m

theorem Forest.bound (p : Forest G E L d) : HasTree (columns G) E d := by
  obtain ⟨J,R,a,b,f,_,le⟩ := p.fits.compress
  have x := f.ranks (sub_refl _)
  have t := row_bound J E
  rw [b.length] at t
  have w : Rows E R :=
    ⟨fun _ m => p.sets.sub (a.subset m),
      fun _ m _ n => p.sets.laminar (a.subset m) (a.subset n)⟩
  exact tree_of_rows w (by omega)
    (fun X s => Int.le_trans (f.ranks s) (b.ranks s)) p.nonneg
    (fun i m => Int.le_trans (use_sub _ a) (p.short i m))

theorem Forest.competitor (p : Forest H E L d) (a : Within E G H) (b : Within E H G) :
    HasTree (columns G) E d :=
  p.bound.eqOn fun _ s => Int.le_antisymm (b.ranks s) (a.ranks s)

end Depth.Oracle.Linear
