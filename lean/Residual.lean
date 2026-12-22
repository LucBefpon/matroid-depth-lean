/-
The direct sum of both children at a completed split. Equality of
these sums gives equality of all budget tests for the two children.
-/
import Seeds
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


def direct (M N : Mat α) (dis : Disj A B) : Mat α where
  r x := M (x ∩ A) + N (x ∩ B)
  zero := by
    rw [show (∅ : S α) ∩ A = ∅ by sets,show (∅ : S α) ∩ B = ∅ by sets,M.zero,N.zero]
    omega
  mono := by
    intro X Y s
    have := M.mono (show X ∩ A ⊆ Y ∩ A by sets)
    have := N.mono (show X ∩ B ⊆ Y ∩ B by sets)
    omega
  card := by
    intro X
    have a := M.card (X ∩ A)
    have b := N.card (X ∩ B)
    have u := n_mono (show (X ∩ A) ∪ (X ∩ B) ⊆ X by sets)
    rw [(show Disj (X ∩ A) (X ∩ B) by sets).add] at u
    omega
  sm := by
    intro X Y
    have l := M.sm (X ∩ A) (Y ∩ A)
    have r := N.sm (X ∩ B) (Y ∩ B)
    rw [show (X ∩ A) ∪ (Y ∩ A) = (X ∪ Y) ∩ A by sets,
      show (X ∩ A) ∩ (Y ∩ A) = (X ∩ Y) ∩ A by sets] at l
    rw [show (X ∩ B) ∪ (Y ∩ B) = (X ∪ Y) ∩ B by sets,
      show (X ∩ B) ∩ (Y ∩ B) = (X ∩ Y) ∩ B by sets] at r
    omega

theorem direct_sides (dj : Disj A B) :
    EqOn (direct M N dj) M A ∧ EqOn (direct M N dj) N B ∧ Skew (direct M N dj) A B := by
  have l : EqOn (direct M N dj) M A := by
    intro Y sub
    change M (Y ∩ A) + N (Y ∩ B) = M Y
    rw [show Y ∩ B = ∅ by sets,show Y ∩ A = Y by sets,N.zero,Int.add_zero]
  have r : EqOn (direct M N dj) N B := by
    intro Y sub
    change M (Y ∩ A) + N (Y ∩ B) = N Y
    rw [(dj.sym.shrink sub (sub_refl _)).inter,show Y ∩ B = Y by sets,M.zero,Int.zero_add]
  refine ⟨l,r,?_⟩
  unfold Skew
  rw [l (sub_refl _),r (sub_refl _)]
  change M ((A ∪ B) ∩ A) + N ((A ∪ B) ∩ B) = _
  rw [show (A ∪ B) ∩ A = A by sets,show (A ∪ B) ∩ B = B by sets]

theorem skew_tree (dj : Disj A B) (s : Skew M A B) :
    HasTree M (A ∪ B) t ↔ HasTree M A t ∧ HasTree M B t := by
  constructor
  · exact fun u => ⟨u.restrict (sub_left _ _),u.restrict (sub_right _ _)⟩
  · rintro ⟨u,v⟩
    exact (prefix_join dj (u.eqOn s.symm.eqOn.symm) (v.eqOn s.eqOn.symm)).mono
      (by unfold connect; rw [s]; omega)

def residual (M : Mat α) (dj : Disj A B) := direct (M ／ B) (M ／ A) dj

theorem residual_tree (dj : Disj A B) :
    HasTree (residual M dj) (A ∪ B) t ↔
      HasTree (M ／ B) A t ∧ HasTree (M ／ A) B t := by
  obtain ⟨l,r,s⟩ := direct_sides (M := M ／ B) (N := M ／ A) dj
  rw [skew_tree dj (show Skew (residual M dj) A B from s)]
  exact ⟨fun h => ⟨h.1.eqOn l,h.2.eqOn r⟩,fun h => ⟨h.1.eqOn l.symm,h.2.eqOn r.symm⟩⟩

theorem residual_r (M : Mat α) (dj : Disj A B) (u : X ⊆ A ∪ B) :
    (residual M dj) X = connect M (A ∪ X) (B ∪ X) - connect M A B := by
  change (M ／ B) (X ∩ A) + (M ／ A) (X ∩ B) = _
  unfold connect
  rw [con_r,con_r,show B ∪ (X ∩ A) = B ∪ X by sets,show A ∪ (X ∩ B) = A ∪ X by sets,
    show A ∪ X ∪ (B ∪ X) = A ∪ B by sets]
  omega

theorem same_residual (dj : Disj A B) (dj' : Disj U V) (e : A ∪ B = U ∪ V)
    (l : Tight M P Q A B) (r : Tight M P Q U V) :
    EqOn (residual M dj) (residual M dj') (A ∪ B) := by
  intro X u
  have v : X ⊆ U ∪ V := by rwa [← e]
  rw [residual_r M dj u,residual_r M dj' v,← l.residual u,← r.residual v,← l.cost,← r.cost]

theorem any_completion (dj : Disj A B) (dj' : Disj U V) (e : A ∪ B = U ∪ V)
    (l : Tight M P Q A B) (r : Tight M P Q U V)
    (a : HasTree (M ／ B) A t) (b : HasTree (M ／ A) B t) :
    HasTree (M ／ V) U t ∧ HasTree (M ／ U) V t := by
  have u := ((residual_tree dj).mpr ⟨a,b⟩).eqOn (same_residual dj dj' e l r)
  rw [e] at u
  exact (residual_tree dj').mp u

end Depth.Oracle
