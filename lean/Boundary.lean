/-
A compatible matroid may have extra labels. Inside the old ground set
marginals are allowed to decrease, and after contracting the protected
part and new labels, all candidate ranks must be unchanged.
-/
import Minors
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

structure Compatible (M N : Mat α) (E A Q : S α) : Prop where
  dis : Disj E Q
  weak : ∀ X Y, X ⊆ E → Y ⊆ E → (N ／ X) Y ≤ (M ／ X) Y
  same : ∀ B, A ⊆ B → B ⊆ E → EqOn (N ／ (B ∪ Q)) (M ／ B) E

theorem Compatible.restrict (c : Compatible M N E A Q) (s : D ⊆ E) :
    Compatible M N D A Q :=
  ⟨c.dis.shrink s (sub_refl _),
    fun X Y a b => c.weak X Y (sub_trans a s) (sub_trans b s),
    fun B a b => (c.same B a (sub_trans b s)).sub s⟩

theorem compatible_extension (dis : Disj E Q) (ex : EqOn L M E)
    (constant : (L ／ A) Q = (L ／ E) Q) (u : J ⊆ Q) :
    Compatible M (L ／ J) E A (Q \ J) := by
  have flat : ∀ U, A ⊆ U → U ⊆ E → (L ／ U) Q = (L ／ E) Q := by
    intro U a b
    have := con_anti L a Q
    have := con_anti L b Q
    omega
  refine ⟨by sets,?_,?_⟩
  · intro X Y a b
    rw [con_comm,← (ex.con a) b]
    exact con_le _ _ _
  · intro B a b X p
    rw [con_con,show J ∪ (B ∪ (Q \ J)) = B ∪ Q by sets,← (ex.con b) p]
    have v := flat B a b
    have w := flat (B ∪ X) (sub_trans a (sub_left _ _)) (un_sub b p)
    rw [con_r] at v w
    rw [con_r,con_r,show (B ∪ Q) ∪ X = (B ∪ X) ∪ Q by sets]
    omega

theorem summ_eqOn (c : Summ M E Y) (e : EqOn M N E) : Summ N E Y := by
  apply (summ_iff c.1).mpr
  rw [← e c.1,← e (sub_sd _ _),← e (sub_refl _),c.eq]
  omega

theorem comp_eqOn (c : Comp M E Y) (e : EqOn M N E) : Comp N E Y :=
  ⟨summ_eqOn c.1 e,c.2.1,fun _ m => c.2.2 (summ_eqOn m (e.symm.sub c.1.1))⟩

theorem exact_eqOn (e : Exact M E d) (q : EqOn M N E) : Exact N E d :=
  ⟨e.1.eqOn q,fun t h => e.2 t (h.eqOn q.symm)⟩

variable {C : α → S α} {H r : Nat} {L : S α}

theorem Parts.transfer (fam : Parts M E B I C) (a : A ⊆ B)
    (c : Compatible M N E A Q) :
    Parts N (E ∪ Q) (B ∪ Q) I C := by
  refine ⟨by have := fam.base; sets,?_,fam.dis⟩
  intro i m
  rw [show (E ∪ Q) \ (B ∪ Q) = E \ B by have := c.dis; sets]
  exact comp_eqOn (fam.comp i m) ((c.same B a fam.base).symm.sub (sub_sd _ _))

theorem Parts.flat_transfer (fam : Parts M E B I C) (a : A ⊆ B)
    (c : Compatible M N E A Q) (p : Flat (excess N (B ∪ Q) C) I P) :
    Flat (excess M B C) I P := by
  refine ⟨p.1,?_⟩
  intro i m miss
  have u := p.2 i m miss
  have q := fam.gain p.1 m miss
  have z := (fam.transfer a c).gain p.1 m miss
  have s := sub_trans (fam.comp i m).1.1 (sub_sd _ _)
  have le := c.weak _ _ (sub_trans (fam.scope p.1) (sub_sd _ _)) s
  rw [c.same B a fam.base s] at z
  omega

theorem Parts.ready_transfer (fam : Parts M E B I C) (a : A ⊆ B)
    (c : Compatible M N E A Q) (p : Ready M B I C L r i) :
    Ready N (B ∪ Q) I C L r i := by
  obtain ⟨X,J,h,x,j,l,nz,y,rp,ht⟩ := p
  refine ⟨X,J,h,x,j,l,nz,y,?_,?_,?_⟩
  · intro k m P S b d
    exact rp k m P S (fam.flat_transfer a c b) (fam.flat_transfer a c d)
  · have s := sub_trans (fam.comp i (x y.1)).1.1 (sub_sd _ _)
    exact ht.1.eqOn ((c.same B a fam.base).symm.sub s)
  · intro k m z tree
    have s := sub_trans (fam.comp k (x (j m))).1.1 (sub_sd _ _)
    exact ht.2 k m z (tree.eqOn ((c.same B a fam.base).sub s))

/-- The same selection works under every compatible change. -/
theorem Parts.uniform (fam : Parts M E B I C) (a : A ⊆ B) (tr : HasTree M E H)
    (bound : excess M B C I ≤ (H : Int)) :
    ∃ L, L ⊆ I ∧ n L ≤ keepBudget H ∧
      ∀ Y, Y ⊆ I \ L → ∀ N Q, Compatible M N E A Q →
        ∀ t, t ≤ (H : Int) → Lifts N ((E \ joined C Y) ∪ Q) (E ∪ Q) t := by
  obtain ⟨L,s,b,r⟩ := fam.select tr bound
  refine ⟨L,s,b,?_⟩
  intro Y u N Q c t le
  have sub := sub_trans (fam.scope (sub_trans u (sub_sd _ _))) (sub_sd _ _)
  rw [show (E \ joined C Y) ∪ Q = (E ∪ Q) \ joined C Y by have := c.dis; sets]
  exact (fam.transfer a c).restore (fun i m => fam.ready_transfer a c (r i m))
    (by omega) u
end Depth.Oracle
