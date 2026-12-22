/-
An arbitrary compatible change can be absorbed by the visible rank.
We first carry the chosen levels through an external direct sum.
-/
import Supply
import Residual
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


theorem direct_compatible (dj : Disj E Q) (M N : Mat α) :
    Compatible M (direct M N dj) E ∅ Q := by
  have dd := dj
  have eq := (direct_sides (M := M) (N := N) dj).1
  refine ⟨dj,fun X Y a b => Int.le_of_eq (eq.con a b),?_⟩
  intro B _ p Y u
  rw [con_r,con_r]
  change M (((B ∪ Q) ∪ Y) ∩ E) + N (((B ∪ Q) ∪ Y) ∩ Q) -
    (M ((B ∪ Q) ∩ E) + N ((B ∪ Q) ∩ Q)) = _
  rw [show ((B ∪ Q) ∪ Y) ∩ E = B ∪ Y by sets,show (B ∪ Q) ∩ E = B by sets,
    show ((B ∪ Q) ∪ Y) ∩ Q = Q by sets,show (B ∪ Q) ∩ Q = Q by sets]
  omega

theorem direct_border (dj : Disj E Q) (M N : Mat α) (s : X ⊆ E) :
    border (direct M N dj) (E ∪ Q) X = border M E X := by
  have dd := dj
  have m := direct_compatible dj M N
  rw [border_cost _ (sub_trans s (sub_left _ _)),border_cost _ s]
  unfold edgeCost
  rw [show (E ∪ Q) \ X = (E \ X) ∪ Q by sets,
    (direct_sides (M := M) (N := N) dj).1 s,
    m.same (E \ X) (by sets) (sub_sd _ _) s]

theorem Compatible.opened (c : Compatible M N E A Q) (s : A ⊆ E) :
    Visible (direct M N c.dis) N (E ∪ Q) (E ∪ Q) (A ∪ Q) := by
  have dj := c.dis
  refine ⟨by sets,sub_refl _,inc_by_one ?_,?_⟩
  · intro Y _ i m
    rw [con_r (direct _ _ _)]
    change _ ≤ M ((Y ∪ {i}) ∩ E) + N ((Y ∪ {i}) ∩ Q) - (M (Y ∩ E) + N (Y ∩ Q))
    rw [mem_un] at m
    rcases m with p|p
    · rw [show (Y ∪ {i}) ∩ E = (Y ∩ E) ∪ {i} by sets,show (Y ∪ {i}) ∩ Q = Y ∩ Q by sets]
      have b := con_anti N (show Y ∩ E ⊆ Y by sets) ({i} : S α)
      have w := c.weak (Y ∩ E) {i} (by sets) (one_sub p)
      rw [con_r M] at w
      omega
    rw [show (Y ∪ {i}) ∩ Q = (Y ∩ Q) ∪ {i} by sets,show (Y ∪ {i}) ∩ E = Y ∩ E by sets]
    have b := con_anti N (show Y ∩ Q ⊆ Y by sets) ({i} : S α)
    rw [con_r N (Y ∩ Q)] at b
    omega
  have u := c.same A (sub_refl _) s (sub_refl _)
  rw [con_r,con_r,show A ∪ Q ∪ E = E ∪ Q by sets,show A ∪ E = E by sets] at u
  change M ((E ∪ Q) ∩ E) + N ((E ∪ Q) ∩ Q) - _ =
    M ((A ∪ Q) ∩ E) + N ((A ∪ Q) ∩ Q) - _
  rw [show (E ∪ Q) ∩ E = E by sets,show (E ∪ Q) ∩ Q = Q by sets,
    show (A ∪ Q) ∩ E = A by sets,show (A ∪ Q) ∩ Q = Q by sets]
  omega

theorem Rebuild.weaken (a : Rebuild M E V A h) (g : Visible M L E E A) :
    Rebuild L E V A h := by
  have mu := g.same a.base a.sub
  refine ⟨a.base,a.sub,?_⟩
  intro N v t e f
  have yn : Visible M N E V A := by
    refine ⟨a.base,a.sub,?_,by have := g.equal; have := v.equal; omega⟩
    intro X Y b c
    have := g.inc b (sub_trans c a.sub)
    have := v.inc b c
    omega
  obtain ⟨R,F,ok⟩ := a.recover N yn t e f
  refine ⟨R,F,ok.lam,ok.fit,by have := ok.size; omega,?_,ok.short⟩
  intro i u
  have w := ok.test i u
  have := g.inc (show (E \ F i) ∩ V ⊆ E \ F i by sets) (sub_sd _ _)
  unfold roomBound at *
  omega


variable {z : Tier α} {r : Int} {l : List (Tier α)}

theorem direct_inside (dj : Disj E Q) (M N : Mat α) (s : X ⊆ E) :
    EqOn (direct M N dj ／ ((E ∪ Q) \ X)) (M ／ (E \ X)) E := by
  have dd := dj
  rw [show (E ∪ Q) \ X = (E \ X) ∪ Q by sets]
  exact (direct_compatible dj M N).same _ (by sets) (sub_sd _ _)

theorem Offered.adjoin (a : Offered M E A x z) (dj : Disj E Q) (N : Mat α) :
    Offered (direct M N dj) (E ∪ Q) (A ∪ Q) x z := by
  have v := a.sub
  have k := a.safe
  have dd := dj
  have u := sub_trans a.summ.1 v
  refine ⟨sub_trans v (sub_left _ _),by sets,a.mem,by rw [direct_border dj _ _ v]; exact a.whole,
    by rw [direct_border dj _ _ u,a.level],a.pos,?_⟩
  obtain ⟨F,I,H,j,d,g⟩ := a.supply
  have w := direct_inside dj M N v
  have p := direct_compatible dj M N
  have b : ∅ ⊆ E \ z.side := by sets
  have eq : (E ∪ Q) \ z.side = (E \ z.side) ∪ Q := by sets
  have sub (i : α) (l : i ∈ I) : F i ⊆ E := sub_trans (g.parts.comp i l).1.1 (sub_sd _ _)
  refine ⟨F,I,H,j,d,by rw [eq]; exact g.parts.transfer b p,g.index,g.label,
    exact_eqOn g.heights (w.symm.sub (sub _ g.index)),g.upper,g.high,g.some,?_,?_,?_⟩
  · intro i n
    rw [direct_border dj _ _ (sub _ (g.high n).1),g.level _ n]
  · intro i n
    obtain ⟨k,o,e,f⟩ := g.tall i n
    exact ⟨k,exact_eqOn o (w.symm.sub (sub _ (g.high n).1)),e,f⟩
  intro P Q a b'
  rw [eq] at a b'
  exact g.many _ _ (g.parts.flat_transfer b p a) (g.parts.flat_transfer b p b')

theorem Trip.adjoin (a : Trip M E A x X h r l) (dj : Disj E Q) (N : Mat α) (s : X ⊆ E) :
    Trip (direct M N dj) (E ∪ Q) (A ∪ Q) x X h r l := by
  induction a with
  | stop => exact .stop _ _ _
  | @more X h r z l a u k w _ ih =>
    refine .more (a.adjoin dj N) u ?_ w (ih (sub_trans a.summ.1 a.sub))
    have eq := direct_inside dj M N s
    unfold border loss
    rw [eq a.sub,eq s,eq (sub_trans (sub_sd _ _) s)]
    exact k

theorem Trip.uniform (g : Trip M E A x D h r l) (s : D ⊆ E) (a : 0 ≤ h) (b : 0 ≤ r)
    (many : 4*r+h < points l) (xe : x ∈ E) (safe : x ∉ A) (ae : A ⊆ E)
    (c : Compatible M N E A Q) (H : Int) :
    Rebuild N (E ∪ Q) ((E \ {x}) ∪ Q) (A ∪ Q) H := by
  have dj := c.dis
  have no : x ∉ A ∪ Q := fun p => Or.elim p safe (dj xe)
  rw [show (E \ {x}) ∪ Q = (E ∪ Q) \ {x} by sets]
  exact ((g.adjoin c.dis N s).deletion a b many no (by sets) H).weaken (c.opened ae)

end Depth.Oracle
