/-
Connectivity after contracting a visible exterior is the exact local
cost of moving an entire group away from that branch.
-/
import Replant
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


def border (M : Mat α) (E C : S α) := M C - loss M E C

theorem border_nn (M : Mat α) (s : C ⊆ E) : 0 ≤ border M E C := by
  have y := M.subadd (E \ C) C
  rw [split_un s] at y
  unfold border loss
  omega

theorem border_summ (s : C ⊆ E) : border M E C = 0 ↔ Summ M E C := by
  have := border_nn M s
  rw [summ_iff s]
  unfold border loss at *
  omega

theorem border_swap (M : Mat α) (s : C ⊆ E) : border M E (E \ C) = border M E C := by
  unfold border loss
  rw [show E \ (E \ C) = C by sets]
  omega

theorem border_sm (M : Mat α) (E C D : S α) :
    border M E (C ∪ D) + border M E (C ∩ D) ≤ border M E C + border M E D := by
  have a := M.sm C D
  have b := M.sm (E \ C) (E \ D)
  rw [show (E \ C) ∪ (E \ D) = E \ (C ∩ D) by sets,
      show (E \ C) ∩ (E \ D) = E \ (C ∪ D) by sets] at b
  unfold border loss
  omega

theorem border_join (M : Mat α) (E : S α) (s : C ⊆ E) (D : S α) :
    border M E (C ∪ D) ≤ border M E C + border M E D := by
  have := border_sm M E C D
  have := border_nn M (show C ∩ D ⊆ E by sets)
  omega

theorem border_disj (M : Mat α) (y : Y ⊆ E) (z : Disj Y C) :
    border (M ／ Y) E C = (M ／ Y) C - loss M E C := by
  unfold border loss
  rw [con_r M Y E,con_r M Y (E \ C),un_of_sub y,un_of_sub (show Y ⊆ E \ C by sets)]
  omega


theorem border_con (M : Mat α) (s : C ⊆ E) (y : Y ⊆ E) :
    border (M ／ Y) E C ≤ border M E C := by
  have b := border_disj M (show Y ∩ C ⊆ E by sets)
    (show Disj (Y ∩ C) (E \ C) by sets)
  rw [border_swap _ s] at b
  have w := border_disj (M ／ (Y ∩ C)) (show Y \ C ⊆ E by sets) (sd_disj Y C)
  rw [con_con,show Y ∩ C ∪ (Y \ C) = Y by sets] at w
  have le := con_le M (Y ∩ C) (E \ C)
  have u := con_le (M ／ (Y ∩ C)) (Y \ C) C
  rw [con_con,show Y ∩ C ∪ (Y \ C) = Y by sets] at u
  have r := border_swap M s
  rw [w]
  unfold border at b r ⊢
  omega

theorem border_anti (M : Mat α) (s : C ⊆ E) (y : Y ⊆ Z) (z : Z ⊆ E) :
    border (M ／ Z) E C ≤ border (M ／ Y) E C := by
  have q := border_con (M ／ Y) s z
  rwa [con_con,un_of_sub y] at q

theorem border_vanish (M : Mat α) (s : C ⊆ Y) (y : Y ⊆ E) :
    border (M ／ Y) E C = 0 := by
  have := border_nn (M ／ Y) (sub_trans s y)
  have := loss_nn (M ／ Y) E C
  have z : (M ／ Y) C = 0 := by rw [con_r,un_of_sub' s]; omega
  unfold border at *
  omega

theorem border_union_zero {I : S α} (f : ∀ i, i ∈ I → F i ⊆ E)
    (eq : ∀ i, i ∈ I → border M E (F i) = 0) :
    border M E (joined F I) = 0 := by
  by_cases e : I = ∅
  · rw [e,join_nil]
    unfold border loss; rw [sd_empty,M.zero]; omega
  obtain ⟨i,p⟩ := nonempty.mp e
  have sub := sub_sd I {i}
  have recu := border_union_zero (I:=I \ {i})
    (fun j z => f j (sub z)) (fun j z => eq j (sub z))
  have a := border_join M E (join_cover (fun j z => f j (sub z))) (F i)
  rw [recu,eq _ p,← join_insert,split_one p] at a
  have := border_nn M (join_cover f)
  omega
termination_by (n I).toNat
decreasing_by rw [n_erase p]; have := n_pos e; omega

theorem border_persist (s : T ⊆ E) (z : border M E T = 0) (c : C ⊆ E)
    (dj : Disj T C) : border (M ／ T) E C = border M E C := by
  have e := (border_summ s).mp z
  rw [border_disj M s dj,e.2.eqOn (show C ⊆ E \ T by sets)]
  rfl

/-- The κ of the text is precisely this connectivity. -/
theorem border_formula (M : Mat α) (C : S α) (y : Y ⊆ E) :
    border (M ／ Y) E C = (M ／ Y) C - loss M E C + (M ／ (E \ C)) Y := by
  unfold border loss
  rw [con_r M Y E,con_r M Y (E \ C),con_r M (E \ C) Y,un_of_sub y,un_comm Y (E \ C)]
  omega


theorem Parts.capacity (a : Parts M E B I F) (p : i ∈ I) :
    loss M E (F i) = (M ／ B) (F i) := by
  have s := (a.comp _ p).1.1
  have sub : F i ⊆ E := sub_trans s (sub_sd _ _)
  rw [← a.private_eq p (show B ⊆ E \ F i by have := a.base; sets) (sub_refl _)
      (sub_refl _),con_r,split_un sub]
  rfl

theorem Parts.increment (a : Parts M E B I F) (s : J ⊆ I) (p : i ∈ I) (q : i ∉ J) :
    excess M B F (J ∪ {i}) - excess M B F J =
      border (M ／ joined F J) E (F i) := by
  have u := a.avoids s p q
  rw [a.gain s p q,border_disj M (sub_trans (a.scope s) (sub_sd _ _))
    (show Disj (joined F J) (F i) by sets),a.capacity p]

def freeAt (M : Mat α) (E I Y : S α) (F : α → S α) : S α :=
  fun i => i ∈ I ∧ border (M ／ Y) E (F i) = 0

theorem Parts.flat (a : Parts M E B I F) (y : Y ⊆ E) :
    Flat (excess M B F) I (freeAt M E I Y F) := by
  let J := freeAt M E I Y F
  have s : J ⊆ I := fun _ p => p.1
  refine ⟨s,?_⟩
  intro i p no
  have sub : F i ⊆ E := sub_trans (a.comp _ p).1.1 (sub_sd _ _)
  have z : border (M ／ Y) E (joined F J) = 0 :=
    border_union_zero (fun _ b => sub_trans (a.comp _ (s b)).1.1 (sub_sd _ _))
      (fun _ h => h.2)
  have u := a.avoids s p no
  have b := border_persist (sub_trans (a.scope s) (sub_sd _ _)) z sub
    (show Disj (joined F J) (F i) by sets)
  rw [con_comm] at b
  have w := border_con (M ／ joined F J) sub y
  rw [b] at w
  have nz : border (M ／ Y) E (F i) ≠ 0 := fun h => no ⟨p,h⟩
  have := border_nn (M ／ Y) sub
  have := a.increment s p no
  unfold J at *
  omega

theorem freeAt.grows (a : Parts M E B I F) (s : Y ⊆ Z) (z : Z ⊆ E) :
    freeAt M E I Y F ⊆ freeAt M E I Z F := by
  rintro i ⟨p,h⟩
  refine ⟨p,?_⟩
  have u := sub_trans (a.comp _ p).1.1 (sub_sd _ _)
  have := border_nn (M ／ Z) u
  have := border_anti M u s z
  omega

theorem freeAt.hit (M : Mat α) (v : V ⊆ E) (p : i ∈ I) (whole : F i ⊆ V)
    (h : i ∉ freeAt M E I (V \ X) F) : Hit (F i) X := by
  apply Classical.byContradiction
  intro no
  exact h ⟨p,border_vanish M (show F i ⊆ V \ X by sets) (sub_trans (sub_sd _ _) v)⟩

theorem freeAt.group (a : Parts M E B I F) (q : J ⊆ freeAt M E I Y F) :
    border (M ／ Y) E (joined F J) = 0 :=
  border_union_zero (fun _ b => sub_trans (a.comp _ (q b).1).1.1 (sub_sd _ _))
      (fun _ h => (q h).2)
end Depth.Oracle
