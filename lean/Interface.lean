/-
The two rank conditions suffice for compatibility. In particular one may
contract any subset of the interface, retaining those labels as loops.
-/
import Encoding
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {a b c r s p q : Int} {f : S α → Int} {Dg ℓ : α → Int}


theorem compatible_gains (dj : Disj E Q) (g : Inc M N E)
    (same : N (E ∪ Q) - N (A ∪ Q) = M E - M A) :
    Compatible M N E A Q := by
  have le (X Y : S α) (u : X ⊆ Y) (v : Y ⊆ E) :
      M X - N (X ∪ Q) ≤ M Y - N (Y ∪ Q) := by
    have := g u v
    have w := con_anti N (sub_left X Q) Y
    rw [con_r,con_r,show X ∪ Q ∪ Y = Y ∪ Q by sets,un_of_sub u] at w
    omega
  have top (X : S α) (u : A ⊆ X) (v : X ⊆ E) :
      M X - N (X ∪ Q) = M E - N (E ∪ Q) := by
    have := le _ _ u v
    have := le _ _ v (sub_refl _)
    omega
  refine ⟨dj,?_,?_⟩
  · intro X Y u v
    have := g (sub_left X Y) (un_sub u v)
    rw [con_r,con_r]
    omega
  intro B a b X v
  have := top B a b
  have := top _ (sub_trans a (sub_left B X)) (un_sub b v)
  rw [con_r,con_r,show B ∪ Q ∪ X = B ∪ X ∪ Q by sets]
  omega

theorem Compatible.contract_open (c : Compatible M N E A Q) (j : J ⊆ A ∪ Q) :
    Compatible M (N ／ J) E A Q := by
  refine ⟨c.dis,?_,?_⟩
  · intro X Y a b
    rw [con_comm]
    exact Int.le_trans (con_le _ _ _) (c.weak X Y a b)
  intro B a b
  rw [con_con,un_of_sub (show J ⊆ B ∪ Q by sets)]
  exact c.same B a b

theorem compatible_self (M : Mat α) (E A : S α) : Compatible M M E A ∅ :=
  ⟨by sets,fun _ _ _ _ => Int.le_refl _, fun _ _ _ => by rw [un_empty]; exact EqOn.refl _ _⟩

theorem compatible_open (dj : Disj E Q) (e : A ⊆ E) (ex : EqOn N M E)
    (gain : (N ／ A) Q = (N ／ E) Q) (j : J ⊆ A ∪ Q) :
    Compatible M (N ／ J) E A Q := by
  apply Compatible.contract_open _ j
  apply compatible_gains dj
  · intro X Y a b
    rw [ex (sub_trans a b),ex b]
    omega
  rw [con_r,con_r,ex e,ex (sub_refl E)] at gain
  omega


/-- Depth-preserving restriction across every height threshold. -/
structure Permanent (M : Mat α) (E V A : S α) : Prop where
  base : A ⊆ V
  sub : V ⊆ E
  tree : ∀ t, HasTree M V t → HasTree M E t

theorem Permanent.id (M : Mat α) (e : A ⊆ E) : Permanent M E E A :=
  ⟨e,sub_refl _,fun _ r => r⟩

theorem Permanent.of_rebuild (v : ∀ t, Rebuild M E V A t) : Permanent M E V A :=
  ⟨(v 0).base,(v 0).sub,fun t => (v t).tree (Int.le_refl _)⟩

theorem Permanent.iff (v : Permanent M E V A) (t : Int) :
    HasTree M V t ↔ HasTree M E t := ⟨v.tree t,fun y => y.restrict v.sub⟩

theorem Permanent.exact (v : Permanent M E V A) (opt : Exact M E d) :
    Exact M V d := ⟨opt.1.restrict v.sub,fun t h => opt.2 t (v.tree t h)⟩

theorem Permanent.shrink (v : Permanent M E V A) (e : B ⊆ A) : Permanent M E V B :=
  ⟨sub_trans e v.base,v.sub,v.tree⟩

theorem Permanent.trans (v : Permanent M E V A) (w : Permanent M V D A) :
    Permanent M E D A :=
  ⟨w.base,sub_trans w.sub v.sub,fun t f => v.tree t (w.tree t f)⟩

theorem exponential_restriction {E : S α} (e : A ⊆ E) (tr : HasTree M E h) :
    ∃ V, A ⊆ V ∧ V ⊆ E ∧ n V ≤ (1+n A)*expBound h ∧
      ∀ N Q, Compatible M N E A Q → Permanent N (E ∪ Q) (V ∪ Q) (A ∪ Q) := by
  by_cases big : (1+n A)*expBound h < n E
  · obtain ⟨x,u,p⟩ := choose_uniform e tr big
    have m := u.1
    have g : A ⊆ E \ {x} := by have := u.2; sets
    obtain ⟨V,a,s,w,b⟩ := exponential_restriction g (tr.restrict (sub_sd E {x}))
    refine ⟨V,a,sub_trans s (sub_sd _ _),w,?_⟩
    intro N Q c
    exact (Permanent.of_rebuild (p N Q c)).trans (b N Q (c.restrict (sub_sd _ _)))
  exact ⟨E,e,sub_refl _,by omega,fun N Q _ => Permanent.id N (by sets)⟩
termination_by (n E).toNat
decreasing_by have := n_erase u.1; have := n_nonneg (E \ {x}); omega

theorem exponential_local (e : A ⊆ E) (opt : Exact M E d) :
    ∃ V, Permanent M E V A ∧ n V ≤ (1+n A)*expBound d ∧ Exact M V d := by
  obtain ⟨V,_,_,w,g⟩ := exponential_restriction e opt.1
  have v := g M ∅ (compatible_self _ _ _)
  rw [un_empty,un_empty,un_empty] at v
  exact ⟨V,v,w,v.exact opt⟩

end Depth.Oracle
