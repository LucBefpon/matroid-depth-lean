/-
Iterate the bounded choices from Locate and Unmarked. A run records
each strictly decreasing restriction and the exact height cap at
which its lifts are guaranteed to work.
-/
import Unmarked
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H g l a b k : Nat}
variable {F : α → S α}

def ReducedBy (M : Mat α) (E A : S α) (H : Nat) (Z : S α) :=
  ∃ B I F g b J, SmallFamily M E A H B I F g b ∧ J ⊆ I ∧
    n (joined F J) ≤ quota H * loadBound H g b ∧
    (∀ i, i ∈ I \ J → Ready M B I F J (H+1) i) ∧ Z = E \ joined F (I \ J)

theorem SmallFamily.select (p : SmallFamily M E A H B I F g b) (tr : HasTree M E H) :
    ∃ Z, ReducedBy M E A H Z := by
  have nn : 0 ≤ rate H^g := Int.pow_nonneg (by have := rate_min H; omega)
  obtain ⟨L,s,k,r⟩ := p.parts.weighted_select tr b nn p.light p.width
  exact ⟨_,B,I,F,g,b,L,p,s,k,r,rfl⟩

theorem ReducedBy.strict (a : ReducedBy M E A H Z) : n Z < n E := by
  obtain ⟨B,I,G,g,b,L,p,_,small,_,rfl⟩ := a
  have le := p.large
  obtain ⟨i,y,m⟩ := not_sub (show ¬I ⊆ L by
    intro s
    have := n_mono (join_sub G s)
    omega)
  obtain ⟨x,q⟩ := nonempty.mp (p.parts.comp i y).2.1
  have w : x ∈ joined G (I \ L) := ⟨i,⟨y,m⟩,q⟩
  have sub := p.parts.scope (sub_sd I L)
  have u := (sub w).1
  exact n_lt (sub_sd E _) (by sets)

theorem ReducedBy.keeps (a : ReducedBy M E A H Z) : Preserves M E A H Z := by
  obtain ⟨B,I,G,g,b,L,p,_,_,ready,rfl⟩ := a
  have sub := p.parts.scope (sub_sd I L)
  refine ⟨by have := p.base; have := p.parts.base; sets,sub_sd _ _,?_,
    Trace.batch p.parts p.base ready (sub_refl _)⟩
  intro N Q c t le
  have sc := sub_trans sub (sub_sd _ _)
  rw [show (E \ joined G (I \ L)) ∪ Q = (E ∪ Q) \ joined G (I \ L) by
    have := c.dis; sets]
  exact (p.parts.transfer p.base c).restore (fun i m => p.parts.ready_transfer p.base c (ready i m))
    (by omega) (sub_refl _)


inductive Compression (M : Mat α) (A : S α) (H : Nat) : S α → S α → Nat → Prop where
  | done {E : S α} (s : A ⊆ E) (fits : n E ≤ (1+n A)*wholeBound H) : Compression M A H E E 0
  | step {E X Z : S α} {k : Nat} (r : ReducedBy M E A H X)
      (t : Compression M A H X Z k) : Compression M A H E Z (k+1)

theorem Compression.keeps (c : Compression M A H E Z k) :
    Preserves M E A H Z ∧ n Z ≤ (1+n A)*wholeBound H ∧ n Z + (k : Int) ≤ n E := by
  induction c with
  | done s fit =>
    exact ⟨⟨s,sub_refl _,fun _ _ _ _ _ => Lifts.id _ _ _,Trace.id _⟩,fit,by omega⟩
  | step p _ ih =>
    obtain ⟨u,v,w⟩ := ih
    have m := p.keeps
    have q := p.strict
    exact ⟨⟨u.marks,sub_trans u.sub m.sub,
      fun N Q a t b => (u.lift N Q (a.restrict m.sub) t b).trans (m.lift N Q a t b),
      u.trace.trans m.trace⟩,v,by omega⟩

theorem compress_exists {E : S α} (tr : HasTree M E H) (s : A ⊆ E) :
    ∃ Z k, Compression M A H E Z k := by
  by_cases fit : n E ≤ (1+n A)*wholeBound H
  · exact ⟨E,0,.done s fit⟩
  obtain ⟨B,I,F,g,b,p⟩ := locate_small tr s (by omega)
  obtain ⟨X,r⟩ := p.select tr
  obtain ⟨Z,k,c⟩ := compress_exists (tr.restrict r.keeps.sub) r.keeps.marks
  exact ⟨Z,k+1,.step r c⟩
termination_by (n E).toNat
decreasing_by have := r.strict; have := n_nonneg X; omega

theorem Compression.lift (c : Compression M A H E Z k) (a : t ≤ (H : Int)) :
    Lifts M Z E t := by
  have p : Compatible M M E A ∅ :=
    ⟨by sets,fun _ _ _ _ => Int.le_refl _,fun _ _ _ => by rw [un_empty]; exact EqOn.refl _ _⟩
  simpa only [un_empty] using c.keeps.1.lift M ∅ p t a

theorem Compression.exact (c : Compression M A H E Z k)
    (tr : HasTree M E H) (q : Exact M Z t) : Exact M E t := by
  have s := c.keeps.1.sub
  have a := q.2 H (tr.restrict s)
  exact ⟨(c.lift a).height q.1,fun _ v => q.2 _ (v.restrict s)⟩

end Depth.Oracle
