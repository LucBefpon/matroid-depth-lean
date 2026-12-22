/-
A single answer for all hidden rank functions. We quantify the input
labelled tree before the compatible matroid and the visible quotient.
The reference rank on the outside labels is the free matroid.
-/
import Consequences
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


def freeRank (α : Type) [Ground α] : Mat α :=
  ⟨n,n_zero,fun u => n_mono u,fun _ => Int.le_refl _,
    fun X Y => Int.le_of_eq (n_add X Y)⟩

theorem nullity_mono (M : Mat α) (e : X ⊆ Y) :
    n X - M X ≤ n Y - M Y := by
  have w := M.subadd X (Y \ X)
  have b := M.card (Y \ X)
  rw [n_sd e] at b
  rw [split_un' e] at w
  omega

theorem Visible.compose (v : Visible M L E E A) (u : Visible L N E V A) :
    Visible M N E V A := by
  refine ⟨u.base,u.sub,?_,?_⟩
  · intro X Y a b
    have := v.inc a (sub_trans b u.sub)
    have := u.inc a b
    omega
  have := v.same u.base u.sub
  have := v.equal
  have := u.equal
  omega

theorem RoomTree.weaken (v : RoomTree M N E V R F t) (g : Visible M L E E A)
    (u : Visible L N E V A) : RoomTree L N E V R F t := by
  have := g.same u.base u.sub
  refine ⟨v.lam,v.fit,by have := v.size; omega,?_,v.short⟩
  intro i h
  have w := v.test i h
  have := g.inc (show (E \ F i) ∩ V ⊆ E \ F i by sets) (sub_sd _ _)
  unfold roomBound at *
  omega

theorem Compatible.dominated (c : Compatible M L E A Q) (e : A ⊆ E) :
    Visible (direct M (freeRank α) c.dis) L (E ∪ Q) (E ∪ Q) (A ∪ Q) := by
  have v := c.opened e
  apply Visible.compose _ v
  refine ⟨v.base,sub_refl _,?_,?_⟩
  · intro X Y a _
    change M (X ∩ E) + n (X ∩ Q) - (M (X ∩ E) + L (X ∩ Q)) ≤
      M (Y ∩ E) + n (Y ∩ Q) - (M (Y ∩ E) + L (Y ∩ Q))
    have := nullity_mono L (show X ∩ Q ⊆ Y ∩ Q by sets)
    omega
  change M ((E ∪ Q) ∩ E) + n ((E ∪ Q) ∩ Q) -
      (M ((E ∪ Q) ∩ E) + L ((E ∪ Q) ∩ Q)) =
    M ((A ∪ Q) ∩ E) + n ((A ∪ Q) ∩ Q) - (M ((A ∪ Q) ∩ E) + L ((A ∪ Q) ∩ Q))
  rw [show (E ∪ Q) ∩ Q = Q by sets,show (A ∪ Q) ∩ Q = Q by sets]
  omega

variable {l : List (Tier α)} {r : Int}

theorem Trip.before_rank (g : Trip M E A x D h r l)
    (a : 0 ≤ h) (b : 0 ≤ r) (many : 4*r+h < points l)
    (sh : Short (E \ {x}) R F t) :
    CommonTree M E (E \ {x}) A R F t := by
  by_cases some : ∃ N, Visible M N E (E \ {x}) A ∧ Valid N (E \ {x}) R F
  · obtain ⟨N,v,m⟩ := some
    let Y := E \ {x}
    let K := fun i => F i ∩ Y
    obtain ⟨G,y⟩ := m.trim.lam.forest
    have trim : Short Y R K t := by
      refine ⟨sh.1,?_⟩
      intro j p
      exact Int.le_trans (n_mono (show above R K {j} ⊆ above R F {j} by unfold K; scopes)) (sh.2 p)
    have scene : Scene M N E A Y x R K G t :=
      ⟨v,rfl,y,m.trim.share,trim,fun i _ => by unfold K; sets⟩
    obtain ⟨U,Z,o⟩ := (g.common a b many scene (.inl m.size)).full
    exact ⟨U,Z,fun L w z => o L w z.trim⟩
  exact ⟨∅,F,fun N v m => False.elim (some ⟨N,v,m⟩)⟩

/-- Uniformity includes visible quotients that need not extend to E. -/
def AnyVisible (M : Mat α) (E A Z : S α) : Prop :=
  ∀ Q, Disj E Q → ∀ R F t, Short (Z ∪ Q) R F t →
    ∃ U G, ∀ L, Compatible M L E A Q → ∀ N,
      Visible L N (E ∪ Q) (Z ∪ Q) (A ∪ Q) → Valid N (Z ∪ Q) R F →
        RoomTree L N (E ∪ Q) (Z ∪ Q) U G t

theorem Trip.any_visible (g : Trip M E A x E h r l) (a : 0 ≤ h) (b : 0 ≤ r)
    (many : 4*r+h < points l) (xe : x ∈ E) (e : A ⊆ E) :
    AnyVisible M E A (E \ {x}) := by
  intro Q dj R F t sh
  have eq : (E \ {x}) ∪ Q = (E ∪ Q) \ {x} := by sets
  rw [eq] at sh
  have u := (g.adjoin dj (freeRank α) (sub_refl E)).before_rank a b many sh
  rw [← eq] at u
  obtain ⟨U,G,p⟩ := u
  refine ⟨U,G,?_⟩
  intro L c N v m
  have w := c.dominated e
  exact (p N (w.compose v) m).weaken w v

theorem uniform_one (e : A ⊆ E) (tr : HasTree M E h)
    (big : (1+n A)*expBound h < n E) :
    ∃ x, x ∈ E \ A ∧ AnyVisible M E A (E \ {x}) := by
  obtain ⟨x,a,l,g,w⟩ := high_score e tr big
  exact ⟨x,a,g.any_visible tr.nonneg tr.nonneg (by omega) a.1 e⟩


theorem RoomTree.valid (a : RoomTree M M E V R F t) (u : V ⊆ E) :
    Valid M E R F :=
  ⟨a.lam,by have := a.size; omega,a.share (visible_id (sub_refl _) u)⟩

/-- Each fixed labelled input tree is lifted simultaneously for all
compatible full matroids. The outside ground is also chosen after Z. -/
def SameTree (M : Mat α) (E A Z : S α) : Prop :=
  ∀ Q, Disj E Q → ∀ R F t, Short (Z ∪ Q) R F t →
    ∃ U G, ∀ L, Compatible M L E A Q → Valid L (Z ∪ Q) R F →
      Valid L (E ∪ Q) U G ∧ Short (E ∪ Q) U G t

theorem AnyVisible.same (v : AnyVisible M E A Z) (a : A ⊆ Z) (b : Z ⊆ E) :
    SameTree M E A Z := by
  intro Q dj R F t sh
  obtain ⟨U,G,p⟩ := v Q dj R F t sh
  refine ⟨U,G,?_⟩
  intro L c z
  have y : Z ∪ Q ⊆ E ∪ Q := by sets
  have q := p L c L (visible_id (by sets) y) z
  exact ⟨q.valid y,q.short⟩

theorem AnyVisible.rebuild (v : AnyVisible M E A Z) (a : A ⊆ Z) (b : Z ⊆ E)
    (c : Compatible M N E A Q) (h : Int) :
    Rebuild N (E ∪ Q) (Z ∪ Q) (A ∪ Q) h := by
  refine ⟨by sets,by sets,?_⟩
  rintro L g t _ ⟨R,F,w,sh⟩
  obtain ⟨U,G,p⟩ := v Q c.dis R F t sh
  exact ⟨U,G,p N c L g w⟩

theorem SameTree.trans (v : SameTree M E A V) (w : SameTree M V A Z) (s : V ⊆ E) :
    SameTree M E A Z := by
  intro Q dj R F t sh
  obtain ⟨T,K,p⟩ := w Q (dj.shrink s (sub_refl _)) R F t sh
  by_cases some : ∃ L, Compatible M L E A Q ∧ Valid L (Z ∪ Q) R F
  · obtain ⟨L,c,z⟩ := some
    obtain ⟨U,G,q⟩ := v Q dj T K t (p L (c.restrict s) z).2
    exact ⟨U,G,fun N d f => q N d (p N (d.restrict s) f).1⟩
  exact ⟨∅,F,fun N d f => False.elim (some ⟨N,d,f⟩)⟩

theorem uniform_restriction {E : S α} (e : A ⊆ E) (tr : HasTree M E h) :
    ∃ V, A ⊆ V ∧ V ⊆ E ∧ n V ≤ (1+n A)*expBound h ∧ SameTree M E A V ∧
      ∀ N Q, Compatible M N E A Q → Permanent N (E ∪ Q) (V ∪ Q) (A ∪ Q) := by
  by_cases big : (1+n A)*expBound h < n E
  · obtain ⟨x,u,p⟩ := uniform_one e tr big
    have g : A ⊆ E \ {x} := by have := u.2; sets
    have sub := sub_sd E {x}
    obtain ⟨V,a,s,w,m,b⟩ := uniform_restriction g (tr.restrict sub)
    refine ⟨V,a,sub_trans s sub,w,(p.same g sub).trans m sub,?_⟩
    intro N Q c
    exact (Permanent.of_rebuild (p.rebuild g sub c)).trans (b N Q (c.restrict sub))
  refine ⟨E,e,sub_refl _,by omega,?_,fun N Q _ => Permanent.id N (by sets)⟩
  intro Q _ R F t sh
  exact ⟨R,F,fun _ _ m => ⟨m,sh⟩⟩
termination_by (n E).toNat
decreasing_by have := n_erase u.1; have := n_nonneg (E \ {x}); omega

end Depth.Oracle
