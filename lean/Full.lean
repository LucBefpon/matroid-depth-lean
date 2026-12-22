/-
The path of rank-c parts in a binary decomposition. We track the
consumed rank from the groups separately from singleton points.
-/
import Groups
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}
variable {f : S α → Int} {a b c p q : Int} {g m l : Nat}
variable {L : List (S α)} {F G : S α} {b : Nat}
variable {w t : Int}

theorem capped_small {M : Mat α} {X : S α} {t : Int}
    (d : DualRank M X (capped g F L)) (pos : 0 < g)
    (full : capped g F L X = 6 * (g : Int))
    (tr : HasTree M X t) (lt : t < 6 * (g : Int)) :
    sigma F L X ≤ 6 * (g : Int) + t := by
  have y := d.le
  obtain ⟨A,B,a,b,dj,e,l,r⟩ := split_witness tr (by omega)
  have c := d.cost dj e
  have nn := l.nonneg
  have q := sigma_add F L A B
  rw [e] at q
  have na := n_nonneg A
  have nb := n_nonneg B
  have ltA := n_lt (show A ⊆ X by sets) (by sets)
  have ltB := n_lt (show B ⊆ X by sets) (by sets)
  by_cases u : capped g F L A = 6 * (g : Int)
  · have h := capped_small (d.side dj e) pos u l
      (by unfold capped at *; have := fee_nn L B; have := n_nonneg (B ∩ F)
          unfold sigma at *; omega)
    unfold capped at *
    omega
  · by_cases v : capped g F L B = 6 * (g : Int)
    · have h := capped_small (d.side dj.sym (by rw [un_comm,e])) pos v r
        (by unfold capped at *; have := fee_nn L A; have := n_nonneg (A ∩ F)
            unfold sigma at *; omega)
      unfold capped at *
      omega
    · unfold capped at *; omega
termination_by (n X).toNat
decreasing_by all_goals omega

def spent (g : Nat) (F X : S α) (w : Int) :=
  11*(g : Int)+1-n (X ∩ F)+w

theorem limit_spent (pos : 0 < g) (d : DualRank M X (capped g F L))
    (full : capped g F L X = 6 * (g : Int))
    (tr : HasTree M X (8*(g : Int) - spent g F X w)) (fin : n (X ∩ F) ≤ 11*(g : Int)+1) :
    w ≤ 3*(g : Int)-1 := by
  by_cases small : 8*(g : Int) - spent g F X w < 6 * (g : Int)
  · have := capped_small d pos full tr small
    have := fee_nn L X
    unfold sigma spent at *
    omega
  · unfold spent at small; omega

structure Route (g : Nat) (F : S α) (L : List (S α)) (X : S α) (w : Int) : Prop where
  full : capped g F L X = 6 * (g : Int)
  fixed : n (X ∩ F) ≤ 11*(g : Int)+1
  nn : 0 ≤ w
  cover : 2*(g : Int) ≤ w + fee L X
  count : slots g w - room (3*g) + (g : Int) ≤ mass F X + w
  reserve : w + bank L X < 3*(g : Int) → slots g w + (g : Int) - 1 ≤ mass F X + w


theorem Route.continue_side (d : Groups (3*g) F E L) (pos : 0 < g)
    (z : Route g F L X w) (s : X ⊆ E) (dj : Disj A B) (e : A ∪ B = X)
    (low : capped g F L A ≠ 6 * (g : Int)) (full : capped g F L B = 6 * (g : Int))
    (m : DualRank M X (capped g F L))
    (l : HasTree (M ／ B) A (8*(g : Int) - spent g F X w - connect M A B))
    (r : HasTree (M ／ A) B (8*(g : Int) - spent g F X w - connect M A B)) :
    Route g F L B (w + fee L A) ∧
      HasTree (M ／ A) B (8*(g : Int) - spent g F B (w + fee L A)) := by
  have eq : connect M A B = sigma F L A := by
    rw [m.cost dj e,full,z.full]
    unfold capped at *
    omega
  have via := inter_partition dj e F
  have v : spent g F B (w + fee L A) = spent g F X w + connect M A B := by
    unfold spent
    unfold sigma at eq
    omega
  have right : HasTree (M ／ A) B (8*(g : Int) - spent g F B (w + fee L A)) :=
    r.mono (by omega)
  have h := z.fixed
  have y := n_nonneg (A ∩ F)
  have c : n (B ∩ F) ≤ 11*(g : Int)+1 := by omega
  have mx := limit_spent pos (m.side dj.sym (by rw [un_comm,e])) full right c
  have p := d.pieces (m := 4*g-(w + fee L A).toNat / 2) pos (m.side dj e)
    (l.mono (by unfold spent at v ⊢; have := z.nn; have := fee_nn L A; omega))
  have nn := z.nn
  have sub : A ∪ B ⊆ E := by rw [e]; exact s
  obtain ⟨f,extra⟩ := d.use_room (sub_trans (sub_left _ _) sub) p nn mx
  have add := mass_add F dj e
  have tot := z.count
  have co := z.cover
  have subfee := fee_add L A B
  rw [e] at subfee
  refine ⟨⟨full,c,Int.add_nonneg nn (fee_nn _ _),by omega,by omega,?_⟩,right⟩
  intro few
  by_cases clean : bank L A = fee L A
  · have down := d.bank_split dj sub clean
    rw [e] at down
    have := z.reserve (by omega)
    omega
  · have := bank_ge L A
    have := extra (by omega)
    omega

theorem Route.end_side (d : Groups (3*g) F E L) (len : L.length = g) (pos : 0 < g)
    (z : Route g F L X w) (s : X ⊆ E) (dj : Disj A B) (e : A ∪ B = X)
    (same : capped g F L A = 6*(g : Int) ↔ capped g F L B = 6*(g : Int))
    (m : DualRank M X (capped g F L))
    (tr : HasTree M X (8*(g : Int) - spent g F X w))
    (l : HasTree (M ／ B) A (8*(g : Int) - spent g F X w - connect M A B))
    (r : HasTree (M ／ A) B (8*(g : Int) - spent g F X w - connect M A B)) :
    False := by
  have fin := z.fixed
  have nn := z.nn
  have full := z.full
  have mx := limit_spent pos m full tr fin
  have cn := m.cost dj e
  have sub := sigma_add F L A B
  rw [e] at sub
  have cov := z.cover
  have left := m.side dj e
  have right := m.side dj.sym (by rw [un_comm,e])
  have nz := l.nonneg
  have rem : 8*(g : Int) - spent g F X w - connect M A B ≤ 2*(g : Int) := by
    unfold spent capped sigma at *
    omega
  have a := d.total_small (show A ⊆ E by sets) (d.pieces pos left (l.mono rem))
  have b := d.total_small (show B ⊆ E by sets) (d.pieces pos right (r.mono rem))
  rw [len] at a b
  have eq := mass_add F dj e
  obtain ⟨lt,less,tiny⟩ := leftovers_small g w pos mx (mass F X) (by rw [Int.mul_assoc]; omega)
  have bank_eq := d.bank_small s (Int.le_of_lt tiny)
  have used : 3*(g : Int) ≤ w + fee L X := by
    by_cases h : w + bank L X < 3*(g : Int)
    · have := z.reserve h; omega
    omega
  have early : 2*(g : Int) ≤ w := by
    have := z.count
    by_cases low : w < 2*(g : Int)
    · have := early_slots w g low pos; omega
    omega
  have high : capped g F L A = 6*(g : Int) := by
    unfold capped spent sigma at *
    omega
  rw [high,same.mp high,full] at cn
  have lr := (l.mono (show _ ≤ 0 by unfold spent; unfold spent at nz; omega)).zero_rank
  have rr := (r.mono (show _ ≤ 0 by unfold spent; unfold spent at nz; omega)).zero_rank
  have lt := left.total
  have rt := right.total
  have total := dj.add
  rw [e] at total
  have := d.charge s
  have := same.mp high
  unfold spent mass at *
  omega


theorem Route.impossible (d : Groups (3*g) F E L) (len : L.length = g) (pos : 0 < g)
    {M : Mat α} {X : S α} {w : Int} (z : Route g F L X w) (s : X ⊆ E)
    (m : DualRank M X (capped g F L))
    (tr : HasTree M X (8*(g : Int) - spent g F X w)) : False := by
  have := m.le
  have := z.full
  obtain ⟨A,B,a,b,dj,e,l,r⟩ := split_witness tr (by omega)
  have ltA := n_lt (show A ⊆ X by sets) (by sets)
  have ltB := n_lt (show B ⊆ X by sets) (by sets)
  have nn := n_nonneg A
  have nn := n_nonneg B
  by_cases u : capped g F L A = 6*(g : Int) ↔ capped g F L B = 6*(g : Int)
  · exact z.end_side d len pos s dj e u m tr l r
  by_cases low : capped g F L A ≠ 6*(g : Int)
  · obtain ⟨v,h⟩ := z.continue_side d pos s dj e low (by omega) m l r
    exact Route.impossible d len pos v (by sets) (m.side dj.sym (by rw [un_comm,e])) h
  · have w := z.continue_side d pos s dj.sym (by rw [un_comm,e]) (by omega) (by omega) m
    rw [show connect M B A = connect M A B by unfold connect; rw [un_comm B A]; omega] at w
    obtain ⟨v,h⟩ := w r l
    exact Route.impossible d len pos v (by sets) (m.side dj e) h
termination_by (n X).toNat
decreasing_by all_goals omega

theorem groups_lower (d : Groups (3*g) F E L) (len : L.length = g) (pos : 0 < g)
    (size : n F = 11*(g : Int)+1) (m : DualRank M E (capped g F L)) :
    ¬HasTree M E (8*(g : Int)) := by
  obtain ⟨tot,fee_eq,bank_eq⟩ := d.totals
  rw [len,show 3*g+g = 4*g by omega] at tot
  rw [len] at fee_eq bank_eq
  have fin : n (E ∩ F) = 11*(g : Int)+1 := by
    rw [show E ∩ F = F by have := d.fixed; sets,size]
  have z : Route g F L E 0 := by
    refine ⟨?_,Int.le_of_eq fin,Int.le_refl _,by omega,?_,?_⟩
    · unfold capped sigma; omega
    · simp [slots,tot]
    · intro h; omega
  intro tr
  exact z.impossible d len pos (sub_refl _) m (tr.mono (by unfold spent; omega))

end Depth.Oracle
