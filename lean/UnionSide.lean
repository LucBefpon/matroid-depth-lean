/-
Whole unions of private summands and their individual components.
-/
import Cohort
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {C' : α → S α}

theorem Parts.single_excess (a : Parts M E B I C') (p : i ∈ I) :
    excess M B C' {i} = border M E (C' i) := by
  unfold excess border
  rw [join_single,a.capacity p]

theorem Parts.all_excess (a : Parts M E B I C') (s : J ⊆ I) :
    excess M B C' J ≤ border M E (E \ B) := by
  exact shared_cap M a.base (a.scope s)

theorem Parts.summ (a : Parts M E B I C') (s : J ⊆ I) :
    Summ (M ／ B) (E \ B) (joined C' J) := by
  apply (border_summ (a.scope s)).mp
  exact border_union_zero (fun _ p => (a.comp _ (s p)).1.1)
    (fun _ p => (border_summ (a.comp _ (s p)).1.1).mpr (a.comp _ (s p)).1)

theorem Parts.new_rank (a : Parts M E B I C') (s : J ⊆ I) :
    EqOn (M ／ (E \ joined C' J)) (M ／ B) (joined C' J) := by
  have b := a.base
  have v := a.scope s
  have e := (a.summ s).2.symm.eqOn
  rwa [con_con,show B ∪ ((E \ B) \ joined C' J) = E \ joined C' J by sets] at e

theorem Parts.new_border (a : Parts M E B I C') (s : J ⊆ I) :
    border M E (joined C' J) = excess M B C' J := by
  have sub := sub_trans (a.scope s) (sub_sd _ _)
  rw [border_cost M sub]
  unfold edgeCost excess
  rw [a.new_rank s (sub_refl _)]

theorem Parts.new_summ (a : Parts M E B I C') (s : J ⊆ I) (p : i ∈ J) :
    Summ (M ／ (E \ joined C' J)) (joined C' J) (C' i) := by
  have e := Ht.summ_in (a.comp i (s p)).1 (a.scope s)
  rw [show joined C' J ∩ C' i = C' i by have := in_union C' p; sets] at e
  exact summ_eqOn e (a.new_rank s).symm

theorem Parts.dj (a : Parts M E B I C') (u : J ⊆ I) (v : K ⊆ I)
    (dj : Disj J K) : Disj (joined C' J) (joined C' K) := by
  rintro _ ⟨i,p,t⟩ ⟨j,q,s⟩
  exact a.dis i (u p) j (v q) (fun e => dj p (e.symm ▸ q)) t s

theorem tree_of_skew (p : HasTree M X t) (q : HasTree M Y t)
    (dj : Disj X Y) (u : Skew M X Y) : HasTree M (X ∪ Y) t := by
  have e : connect M X Y = 0 := by unfold connect; rw [u]; omega
  have z := prefix_join dj (p.eqOn u.symm.eqOn.symm) (q.eqOn u.eqOn.symm)
  exact z.mono (by omega)

theorem Parts.join_tree {J : S α} (a : Parts M E B I C') (s : J ⊆ I) (tt : 0 ≤ t)
    (all : ∀ i, i ∈ J → HasTree (M ／ B) (C' i) t) :
    HasTree (M ／ B) (joined C' J) t := by
  by_cases q : J = ∅
  · rw [q,join_nil]
    exact (tree_zero (Mat.zero _)).mono tt
  obtain ⟨i,p⟩ := nonempty.mp q
  have b := sub_sd J {i}
  have r := a.join_tree (sub_trans b s) tt (fun j u => all j (b u))
  have dj := a.avoids (sub_trans b s) (s p) (show i ∉ J \ {i} by sets)
  have skew := (a.comp _ (s p)).1.2.symm.sub dj (sub_refl _)
  have e := tree_of_skew r (all i p) (by sets) skew
  rwa [← join_insert,split_one p] at e
termination_by (n J).toNat
decreasing_by rw [n_erase p]; have := n_pos q; omega


/-- The private matroid survives because the missing label is in another
component. Contract the old exterior, then restrict to this component. -/
theorem Parts.visible (a : Parts M E B I C') (b : A ⊆ B) (u : B ⊆ V)
    (v : Visible M N E V A) (r : Valid N V R F) (sh : Short V R F t)
    (p : i ∈ I) (c : C' i ⊆ V) : HasTree (M ／ B) (C' i) t := by
  have e := (a.comp _ p).1.1
  have tree : HasTree N V t := ⟨R,F,r,sh⟩
  have w := (tree.contract u).restrict (show C' i ⊆ V \ B by sets)
  exact w.eqOn ((v.con b u).symm.sub c)

theorem Parts.restore_marks (a : Parts M E B I C') (v : Visible M N E V A)
    (old : Forest R F G) (sh : Short V R F t)
    (o : J ⊆ I) (y : K ⊆ I) (dj : Disj J K)
    (safe : A ⊆ B)
    (eq : excess M B C' (J ∪ K) = excess M B C' J)
    (pay : ∀ i, i ∈ K → Pays (M ／ B) (C' i) R F G t X)
    (hi : U ⊆ V) (lo : A ⊆ U) (inside : joined C' J ∪ joined C' K ⊆ U)
    (s : T ⊆ R) (r : Share N U T F) :
    ∃ L, L ⊆ T ∧ Share N (U \ joined C' K) (T \ L) F ∧
      N U - N (U \ joined C' K) = totalCap (M ／ B) K C' ∧
      Counted (M ／ B) K C' R F G X L := by
  have sep : Separate K C' := fun i p j q => a.dis i (y p) j (y q)
  have h := a.scope y
  exact count_marks old sh r s hi (show A ∪ joined C' J ⊆ U by sets)
    sep (sub_trans (sub_right _ _) inside) (by
      have := a.dj o y dj; sets) pay (by
    intro i p Q e w no
    have use := in_union C' p
    have c := sub_trans use (sub_trans (sub_right _ _) inside)
    have u := a.increment o (y p) (fun m => dj m p)
    have b := a.weight.mono _ _ (un_sub (sub_left J K) (one_sub (Or.inr p : i ∈ J ∪ K))) (un_sub o y)
    have l := border_nn (M ／ joined C' J) (sub_trans c (sub_trans hi v.sub))
    have free : border (M ／ joined C' J) E (C' i) = 0 := by omega
    have x := fixed_after_reserve v (sub_trans c hi) free e w no
    have d := (a.comp _ (y p)).1.1
    exact x.trans (a.private_eq (y p) (show B ⊆ E \ C' i by have := a.base; sets) (sub_refl _)))
end Depth.Oracle
