/-
Section 7. The ambient rank is M. On visible labels V use a compatible
quotient rank N. The whole group E \ B may move.
-/
import Release
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

def Inc (M N : Mat α) (E : S α) : Prop :=
  ∀ ⦃U V⦄, U ⊆ V → V ⊆ E → M U - N U ≤ M V - N V

theorem inc_by_one (s : ∀ Y, Y ⊆ V → ∀ i, i ∈ V →
    (N ／ Y) {i} ≤ (M ／ Y) {i}) : Inc M N V := by
  intro U W a b
  by_cases e : W ⊆ U
  · rw [sub_anti a e]; omega
  obtain ⟨i,h,g⟩ := not_sub e
  have m : U ⊆ W \ {i} := by sets
  have d := sub_trans (sub_sd W {i}) b
  have u := inc_by_one s m d
  have f := s _ d i (b h)
  rw [con_r,con_r,split_one h] at f
  omega
termination_by U W _ _ => (n W).toNat
decreasing_by have := n_pos (nonempty_of h); rw [n_erase h]; omega

structure Visible (M N : Mat α) (E V B : S α) : Prop where
  base : B ⊆ V
  sub : V ⊆ E
  inc : Inc M N V
  equal : M V - N V = M B - N B

/-- An upper bound on surviving edges with new exterior D. -/
def roomBound (M N : Mat α) (E V D : S α) : Int :=
  M E - (M V - N V) - M D + M (D ∩ V) - N (D ∩ V)

theorem visible_id (b : B ⊆ V) (s : V ⊆ E) : Visible M M E V B :=
  ⟨b,s,by intro U D i j; omega,by omega⟩

theorem Visible.same (g : Visible M N E V B) (a : B ⊆ U) (b : U ⊆ V) :
    M V - N V = M U - N U := by
  have := g.inc a b
  have := g.inc b (sub_refl _)
  have := g.equal
  omega

theorem Visible.allow (g : Visible M N E V B) (D : S α) :
    roomBound M N E V D ≤ M E - M D := by
  have := g.inc (show D ∩ V ⊆ V by sets) (sub_refl _)
  unfold roomBound
  omega

theorem Visible.full (g : Visible M N E V B) (a : B ⊆ D) :
    roomBound M N E V D = M E - M D := by
  have b := g.base
  have := g.same (show B ⊆ D ∩ V by sets) (show D ∩ V ⊆ V by sets)
  unfold roomBound
  omega

/-- On the attachment path the new exterior lies in B. Remove the
visible private capacity on the retained labels U, then add the fresh
private rank. This works both before and after the extra edge marks. -/
theorem Visible.on_path (g : Visible M N E V B) (a : B ⊆ U) (b : U ⊆ V)
    (X : S α) :
    loss N U X - loss (M ／ B) U X + (M E - M B) ≤ roomBound M N E V (B \ X) := by
  have q := g.same a b
  have z := g.same (sub_left B (U \ X)) (show B ∪ (U \ X) ⊆ V by sets)
  have eq := g.equal
  have h := N.sm B (U \ X)
  have c := g.base
  unfold loss roomBound
  rw [con_r,con_r,show B ∪ U = U by sets,show (B \ X) ∩ V = B \ X by sets]
  rw [show B ∩ (U \ X) = B \ X by sets] at h
  omega

/-- Away from the path, the exact exterior rank gain is sufficient. -/
theorem Visible.off_path (g : Visible M N E V B) (a : B ⊆ U) (b : U ⊆ V)
    (X : S α) :
    loss N U X - (M (E \ (B ∩ X)) - M (U \ X) - (M E - M U))
      ≤ roomBound M N E V (E \ (B ∩ X)) := by
  have q := g.same a b
  have v := g.sub
  have := g.inc (show U \ X ⊆ (E \ (B ∩ X)) ∩ V by sets) (show _ ⊆ V by sets)
  unfold loss roomBound
  omega

/-- The visible part of the reserved set spans all the excess of the
moving group. This hypothesis is needed even when only one label is new. -/
theorem Visible.off_shared (g : Visible M N E V B) (a : B ⊆ U) (b : U ⊆ V)
    (sp : M (E \ B) - M (U \ B) = M E - M U) (X : S α) :
    loss N U X - loss M (U \ B) X ≤ roomBound M N E V (E \ (B ∩ X)) := by
  apply Int.le_trans _ (g.off_path a b X)
  have v := g.sub
  have j := M.sm (U \ X) (E \ B)
  rw [show (U \ X) ∪ (E \ B) = E \ (B ∩ X) by sets,
      show (U \ X) ∩ (E \ B) = (U \ B) \ X by sets] at j
  unfold loss
  omega

theorem Visible.bigger (v : Visible M N E V A) (s : A ⊆ B) (u : B ⊆ V) :
    Visible M N E V B := ⟨u,v.sub,v.inc,v.same s u⟩

theorem Visible.con (v : Visible M N E V A) (s : A ⊆ B) (u : B ⊆ V) :
    EqOn (M ／ B) (N ／ B) V := by
  intro X p
  have e := v.same s u
  have f := v.same (sub_trans s (sub_left _ _)) (un_sub u p)
  rw [con_r,con_r]
  omega

end Depth.Oracle
