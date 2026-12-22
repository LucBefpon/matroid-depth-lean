/-
Two explicit payments on each branch. Each one, even before capping
by the branch size, leaves no more edges than the hidden rank permits.
-/
import Forecast
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


open Classical

noncomputable def firstDemand (M : Mat α) (E V B Q : S α) (F : α → S α) (i : α) :=
  loss (M ／ B) V (F i) + if i ∈ Q then 0 else border (M ／ (V \ F i)) E (E \ B)

noncomputable def lastTerm (M : Mat α) (U B Q : S α) (F : α → S α) (i : α) :=
  if i ∈ Q then loss (M ／ B) U (F i) else loss M (U \ B) (F i)

noncomputable def secondDemand (M : Mat α) (U B Q : S α) (F : α → S α)
    (p : Forecast α) (i : α) := p.charge i + lastTerm M U B Q F i

noncomputable def demand (M : Mat α) (E V U B Q : S α) (F : α → S α)
    (p : Forecast α) (i : α) := min (firstDemand M E V B Q F i) (secondDemand M U B Q F p i)

theorem first_fee (b : Visible M N E V B) (v : Share N V R F)
    (a : Forest R F G) (p : i ∈ R) :
    n (G i) - firstDemand M E V B Q F i ≤ quotaAt M N E V B Q F i := by
  have le := Int.le_trans (n_mono (a.scope p)) (v (F i))
  have e := sub_trans b.base b.sub
  unfold quotaAt firstDemand
  split
  · rename_i u
    rw [shift_in e u]
    have := b.on_path b.base (sub_refl V) (F i)
    omega
  · rename_i u
    rw [shift_out u]
    have h := b.off_path b.base (sub_refl V) (F i)
    have m := b.sub
    have n := b.base
    have z := border_formula M (E \ B) (sub_trans (sub_sd V (F i)) m)
    rw [con_r,loss,
      show E \ (E \ B) = B by sets,show (V \ F i) ∪ (E \ B) = E \ (B ∩ F i) by sets] at z
    rw [loss,con_r M B V,un_of_sub n]
    omega

/-- The complementary assignment bounds all old unmarked edges whether
or not the edge defining the branch is marked. -/
theorem after_marks (a : Forest R F G) (p : i ∈ R)
    (v : Share N U (R \ J) F) :
    n (G i) ≤ loss N U (F i) + n (G i ∩ J) := by
  have e : G i \ J ⊆ below (R \ J) F (F i) := fun _ h =>
    ⟨⟨a.rows _ p h.1,h.2⟩,a.labels p h.1⟩
  have le := Int.le_trans (n_mono e) (v _)
  have u := n_un (G i \ J) (G i ∩ J)
  rw [show G i \ J ∪ (G i ∩ J) = G i by sets] at u
  omega



variable {p : Forecast α}

theorem second_fee_on (b : Visible M N E V B) (lo : B ⊆ U) (hi : U ⊆ V)
    (v : Allocation N V U R R F G p) (a : Forest R F G) (r : i ∈ R) (q : i ∈ Q) :
    n (G i) - secondDemand M U B Q F p i ≤ quotaAt M N E V B Q F i := by
  obtain ⟨_,_,m,_,k⟩ := v
  have le := after_marks a r m
  have e := sub_trans b.base b.sub
  unfold quotaAt secondDemand lastTerm
  rw [ite_eq_left q,ite_eq_left q,shift_in e q]
  have := b.on_path lo hi (F i)
  have := k i r
  omega

theorem second_fee_off (b : Visible M N E V B) (lo : B ⊆ U) (hi : U ⊆ V)
    (sp : M (E \ B) - M (U \ B) = M E - M U)
    (v : Allocation N V U R R F G p) (a : Forest R F G) (r : i ∈ R) (q : i ∉ Q) :
    n (G i) - secondDemand M U B Q F p i ≤ quotaAt M N E V B Q F i := by
  obtain ⟨_,_,m,_,k⟩ := v
  have le := after_marks a r m
  unfold quotaAt secondDemand lastTerm
  rw [ite_eq_right q,ite_eq_right q,shift_out q]
  have := b.off_shared lo hi sp (F i)
  have := k i r
  omega

theorem demand_enough (b : Visible M N E V B) (lo : B ⊆ U) (hi : U ⊆ V)
    (sp : M (E \ B) - M (U \ B) = M E - M U)
    (v : Allocation N V U R R F G p) (a : Forest R F G) (m : Share N V R F)
    (Q : S α) (r : i ∈ R) :
    n (G i) - demand M E V U B Q F p i ≤ quotaAt M N E V B Q F i := by
  have w := first_fee (Q:=Q) b m a r
  have q : n (G i) - secondDemand M U B Q F p i ≤ quotaAt M N E V B Q F i := by
    by_cases g : i ∈ Q
    · exact second_fee_on b lo hi v a r g
    exact second_fee_off b lo hi sp v a r g
  unfold demand
  omega
end Depth.Oracle
