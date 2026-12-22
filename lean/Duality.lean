/-
The dual on a labelled scope, using loops for the remaining names.
-/
import DualCost
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


def opposite (M : Mat α) (E : S α) : Mat α where
  r X := n (X ∩ E) + M (E \ X) - M E
  zero := by simp [show ∅ ∩ E = ∅ by sets,show E \ ∅ = E by sets]
  mono := by
    intro X Y sub
    have g := M.growth (show E \ Y ⊆ E \ X by sets)
    rw [show E \ Y = E \ (Y ∩ E) by sets,
        show E \ X = E \ (X ∩ E) by sets,
        n_sd (show Y ∩ E ⊆ E by sets), n_sd (show X ∩ E ⊆ E by sets)] at g
    rw [show E \ (Y ∩ E) = E \ Y by sets, show E \ (X ∩ E) = E \ X by sets] at g
    omega
  card := by
    intro X
    have := n_mono (show X ∩ E ⊆ X by sets)
    have := M.mono (sub_sd E X)
    omega
  sm := by
    intro X Y
    have g := n_add (X ∩ E) (Y ∩ E)
    have q := M.sm (E \ X) (E \ Y)
    rw [show (X ∩ E) ∪ (Y ∩ E) = (X ∪ Y) ∩ E by sets,
        show (X ∩ E) ∩ (Y ∩ E) = (X ∩ Y) ∩ E by sets] at g
    rw [show (E \ X) ∪ (E \ Y) = E \ (X ∩ Y) by sets,
        show (E \ X) ∩ (E \ Y) = E \ (X ∪ Y) by sets] at q
    omega

theorem opposite_rank (M : Mat α) (s : X ⊆ E) :
    opposite M E X = n X + M (E \ X) - M E := by
  unfold opposite
  simp only [show X ∩ E = X by sets]

theorem opposite_total (M : Mat α) (E : S α) :
    opposite M E E = n E - M E := by
  rw [opposite_rank M (sub_refl _),show E \ E = ∅ by sets,M.zero,Int.add_zero]

theorem opposite_dual (M : Mat α) (E : S α) : DualRank (opposite M E) E M.r := by
  intro X s
  unfold loss
  rw [opposite_total,opposite_rank M (sub_sd _ _),n_sd s,show E \ (E \ X) = X by sets]
  omega

theorem opposite_twice (M : Mat α) (E : S α) :
    EqOn (opposite (opposite M E) E) M E := by
  intro X s
  rw [opposite_rank _ s]
  have h := opposite_dual M E X s
  unfold loss at h
  omega

theorem opposite_basis (s : X ⊆ E) :
    Indep (opposite M E) X ↔ M (E \ X) = M E := by
  unfold Indep
  rw [opposite_rank M s]
  omega

theorem Basis.opposite (b : Basis M E D) :
    Basis (Depth.Oracle.opposite M E) E (E \ D) := by
  have s := b.1
  refine ⟨sub_sd _ _,(opposite_basis (sub_sd _ _)).mpr ?_,?_⟩
  · rw [show E \ (E \ D) = D by sets,b.2.2]
  rw [opposite_rank M (sub_sd _ _),n_sd s,show E \ (E \ D) = D by sets,
    b.2.2,b.size,opposite_total]
  omega

end Depth.Oracle
