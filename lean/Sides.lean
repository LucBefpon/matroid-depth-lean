/-
Component partitions inside an arbitrary contraction and the shared
rank of a side. The ambient M and E stay fixed in this hierarchy.
-/
import Weights
import Binary
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H : Nat}

/-- Choose one distinct index in each component. -/
theorem component_list (M : Mat α) (s : B ⊆ E) :
    ∃ I C, Parts M E B I C ∧ joined C I = E \ B := by
  classical
  let P := fun I => ∃ C, Parts M E B I C ∧ ∀ i, i ∈ I → i ∈ C i
  have base : P ∅ :=
    ⟨fun _ => ∅,⟨s,fun _ m => False.elim m,fun _ m => False.elim m⟩, fun _ m => False.elim m⟩
  obtain ⟨I,⟨C,p,rep⟩,maxi⟩ := large_set P ∅ base
  refine ⟨I,C,p,sub_anti (p.scope (sub_refl _)) ?_⟩
  intro x m
  apply Classical.byContradiction
  intro bad
  have miss : x ∉ I := fun v => bad ⟨x,v,rep x v⟩
  obtain ⟨Y,mem,c⟩ := exists_comp (M ／ B) m
  let F := fun i => if i = x then Y else C i
  have fresh : ∀ j, j ∈ I → Disj Y (C j) := by
    intro j h
    exact c.disj (p.comp j h) (fun e => bad ⟨j,h,e ▸ mem⟩)
  have aux : P (I ∪ {x}) := by
    refine ⟨F,⟨s,?_,?_⟩,?_⟩
    · intro i hi
      rcases hi with h|h
      · simpa [F,show i ≠ x from fun u => miss (u ▸ h)] using p.comp i h
      · change i = x at h
        simpa [F,h] using c
    · intro i hi j hj ne
      by_cases a : i = x
      · have b : j ≠ x := by sets
        simpa [F,a,b] using fresh j (by sets)
      by_cases b : j = x
      · simpa [F,a,b] using (fresh i (by sets)).sym
      simpa [F,a,b] using p.dis i (by sets) j (by sets) ne
    · intro i m
      by_cases h : i = x
      · simpa [F,h] using mem
      simpa [F,h] using rep i (by sets)
  have eq := eq_of_card (sub_left I {x}) (maxi _ aux)
  exact miss (eq.symm ▸ (show x ∈ I ∪ {x} from Or.inr rfl))

def edgeCost (M : Mat α) (E X : S α) := M X - (M ／ (E \ X)) X

theorem edgeCost_nn (M : Mat α) (E X : S α) : 0 ≤ edgeCost M E X := by
  have := con_le M (E \ X) X
  unfold edgeCost; omega

theorem subside (M : Mat α) (s : X ⊆ E) (u : Y ⊆ X) :
    M ／ (E \ X) ／ (X \ Y) = M ／ (E \ Y) := by
  rw [con_con, show (E \ X) ∪ (X \ Y) = E \ Y by sets]

theorem summ_side (s : X ⊆ E) (q : Summ (M ／ (E \ X)) X Y) :
    EqOn (M ／ (E \ Y)) (M ／ (E \ X)) Y := by
  rw [← subside M s q.1]
  exact q.2.symm.eqOn

theorem summ_cost (s : X ⊆ E) (q : Summ (M ／ (E \ X)) X Y) :
    edgeCost M E Y ≤ edgeCost M E X := by
  unfold edgeCost
  rw [summ_side s q (sub_refl _)]
  exact con_loss M _ q.1

theorem side_cost (M : Mat α) (s : X ⊆ E) (dj : Disj Y Z) (eq : Y ∪ Z = X) :
    edgeCost M E Y ≤ edgeCost M E X + connect (M ／ (E \ X)) Y Z := by
  have q : Y ⊆ X := by sets
  have r := con_loss M (E \ X) q
  unfold edgeCost connect
  rw [← subside M s q,show X \ Y = Z by sets,con_r (M ／ (E \ X)) Z,un_comm Z Y,eq]
  omega

theorem positive_split (q : Conn M X) (y : Y ≠ ∅) (z : Z ≠ ∅)
    (dj : Disj Y Z) (eq : Y ∪ Z = X) : 0 < connect M Y Z := by
  apply Classical.byContradiction
  intro bad
  unfold connect at bad
  have u : Summ M X Y := by
    apply (summ_iff (by sets)).mpr
    rw [show X \ Y = Z by sets]
    rw [eq] at bad
    omega
  have := q.2 u y
  apply z; sets

theorem Reduced.no_mark (red : Reduced M E A H) (s : X ⊆ E)
    (no : Disj A X) (D : 0 ≤ d) (k : Nat) (b : edgeCost M E X ≤ (k : Int))
    (per : ∀ Y, Comp (M ／ (E \ X)) X Y → ∀ j : Nat, edgeCost M E Y ≤ (j : Int) →
      n Y ≤ (1 + n (Y ∩ A)) * (d * (4 : Int)^j)) :
    n X ≤ quota H * (d * (4 : Int)^k) := by
  obtain ⟨I,F,fam,cov⟩ := component_list M (sub_sd E X)
  have e : E \ (E \ X) = X := by sets
  rw [e] at cov
  rw [← cov]
  refine red.light_bound fam (by have := red.marks; sets) k D ?_ ?_
  · intro i m j hj
    have q := fam.comp i m
    rw [e] at q
    unfold excess at hj
    rw [join_single] at hj
    have hy : edgeCost M E (F i) ≤ (j : Int) := by
      unfold edgeCost
      rw [summ_side s q.1 (sub_refl _)]
      exact hj
    have w := per (F i) q j hy
    rw [show F i ∩ A = ∅ by have := q.1.1; sets,n_zero,Int.add_zero,Int.one_mul] at w
    exact w
  · unfold excess
    rw [cov]; exact b

theorem Reduced.by_components {X : S α} (red : Reduced M E A H) (s : X ⊆ E)
    (D : 0 ≤ d) (k : Nat) (b : edgeCost M E X ≤ (k : Int))
    (per : ∀ Y, Comp (M ／ (E \ X)) X Y → ∀ j : Nat, edgeCost M E Y ≤ (j : Int) →
      n Y ≤ (1 + n (Y ∩ A)) * (d * (4 : Int)^j)) :
    n X ≤ (quota H + 2*n (X ∩ A)) * (d * (4 : Int)^k) := by
  by_cases no : Disj A X
  · rw [no.sym.inter,n_zero,Int.mul_zero,Int.add_zero]
    exact red.no_mark s no D k b per
  obtain ⟨x,hx,ax⟩ : Hit X A := by sets
  obtain ⟨Y,m,q⟩ := exists_comp (M ／ (E \ X)) hx
  have y := q.1.1
  have other := Ht.summ_sd q.1
  have v := Reduced.by_components (X := X \ Y) red (sub_trans other.1 s) D k (Int.le_trans (summ_cost s other) b)
    (fun Z c => by
      have j := comp_eqOn c (summ_side s other)
      exact per Z ⟨Ht.summ_trans other j.1,j.2⟩)
  have u := per Y q k (Int.le_trans (summ_cost s q.1) b)
  have p := n_pos (nonempty_of (show x ∈ Y ∩ A from ⟨m,ax⟩))
  have a : n ((X \ Y) ∩ A) = n (X ∩ A) - n (Y ∩ A) := by
    rw [show (X \ Y) ∩ A = (X ∩ A) \ (Y ∩ A) by sets, n_sd (by sets)]
  have d' := Int.mul_le_mul_of_nonneg_right
    (show quota H + 2*n ((X \ Y) ∩ A) + (1 + n (Y ∩ A)) ≤ quota H + 2*n (X ∩ A) by omega)
    (show 0 ≤ d * (4 : Int)^k from Int.mul_nonneg D (Int.pow_nonneg (by decide)))
  rw [Int.add_mul (quota H + 2*n ((X \ Y) ∩ A))] at d'
  rw [n_sd y] at v
  omega
termination_by (n X).toNat
decreasing_by have := n_lt other.1 (by sets); have := n_nonneg (X \ Y); omega

end Depth.Oracle
