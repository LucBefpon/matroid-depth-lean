/-
Uniform bounded restrictions, including after adjoining and contracting
any set of new elements whose marginal is constant from A through E.
-/
import Universal
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H : Nat}

theorem branch_two (h : 0 < H) : 2 ≤ branching H := by
  unfold branching keepBudget
  have := Int.mul_nonneg (show 0 ≤ ((H+1 : Nat) : Int) by omega) (binary_nn H)
  omega

theorem Reduced.cluster_size (red : Reduced M E A H)
    (va : Valid M E R F) (fa : ∀ i, i ∈ R → F i ⊆ E)
    (sh : Short E R F H) (pos : 0 < H) (k : Nat)
    (cl : Cluster E R F X) (s : X ⊆ E)
    (budget : (H : Int) + 1 ≤ n (above R F X) + (k : Int)) :
    n X ≤ (1 + n (X ∩ A)) * (branching H)^k := by
  have one : ∀ Y : S α, ∀ r : Nat, 1 ≤ (1 + n (Y ∩ A)) * (branching H)^r := by
    intro Y r
    have nn := n_nonneg (Y ∩ A)
    have := Int.mul_le_mul_of_nonneg_left (pow_pos H r) (show 0 ≤ 1 + n (Y ∩ A) by omega)
    rw [Int.mul_one] at this
    omega
  induction k generalizing X with
  | zero =>
    by_cases ne : X = ∅
    · apply Int.le_trans _ (one X 0); rw [ne,n_zero]; omega
    have := ancestor_bound sh s ne
    omega
  | succ k ih =>
    by_cases small : n X ≤ 1
    · exact Int.le_trans small (one X _)
    obtain ⟨I,D,fam,cov⟩ := partition va.lam (show 1 < n X by omega)
    have ar := red.arity va fa sh cl s (by intro e; rw [e,n_zero] at small; omega) fam
    have per : ∀ i, i ∈ I → n (D i) ≤ (1 + n (D i ∩ A)) * (branching H)^k := by
      intro i m
      have child := fam.child i m
      rcases child.type with ⟨x,q⟩|⟨j,w,q⟩
      · apply Int.le_trans _ (one _ _); rw [q,n_one]; omega
      · have up := child.small
        have less := child.proper
        rw [q] at up less
        have := strict_ancestor up less w
        rw [q]
        exact ih (Or.inr ⟨j,w,rfl⟩) (fa j w) (by omega)
    have total := sum_marked fam per
    rw [cov] at total
    have lim : n I + n (X ∩ A) ≤ (1 + n (X ∩ A)) * branching H := by
      have := Int.mul_le_mul_of_nonneg_left (branch_two pos) (n_nonneg (X ∩ A))
      rw [Int.add_mul,Int.one_mul]
      omega
    have mul := Int.mul_le_mul_of_nonneg_right lim
      (show 0 ≤ (branching H)^k by have := pow_pos H k; omega)
    rw [Int.pow_succ,Int.mul_comm (branching H ^ k),← Int.mul_assoc]
    exact Int.le_trans total mul

theorem Reduced.size (red : Reduced M E A H) :
    n E ≤ (1 + n A) * sizeBound H := by
  obtain ⟨R,F,va,sh,fa⟩ := red.tree.trim
  by_cases pos : 0 < H
  · have u := red.cluster_size va fa sh pos (H+1) (Or.inl rfl) (sub_refl _)
      (by have := n_nonneg (above R F E); omega)
    rwa [show E ∩ A = A by have := red.marks; sets] at u
  · have q : H = 0 := by omega
    subst H
    have eq : sizeBound 0 = 1 := by decide
    rw [eq,Int.mul_one]
    by_cases small : n E ≤ 1
    · have := n_nonneg A; omega
    obtain ⟨I,D,fam,cov⟩ := partition va.lam (show 1 < n E by omega)
    have ar := red.arity va fa sh (Or.inl rfl) (sub_refl _)
      (by intro e; rw [e,n_zero] at small; omega) fam
    have per : ∀ i, i ∈ I → n (D i) ≤ 1 := by
      intro i m
      rcases (fam.child i m).type with ⟨x,hx⟩|⟨j,w,_⟩
      · rw [hx,n_one]; omega
      · obtain ⟨x,g,h⟩ := va.share.edge_hits w
        have u := n_pos (nonempty_of
          (show j ∈ above R F {x} from ⟨w,one_sub h⟩))
        have z := sh.2 g
        omega
    have total := join_size D 1 per
    rw [cov,Int.mul_one] at total
    rw [show E ∩ A = A by have := red.marks; sets, show branching 0 = 1 by decide] at ar
    omega

theorem protected_restriction (tr : HasTree M E H) (s : A ⊆ E) :
    ∃ Z, Preserves M E A H Z ∧ n Z ≤ (1 + n A) * wholeBound H := by
  obtain ⟨Z,p,q⟩ := reduce_exists tr s
  exact ⟨Z,p,q.universal⟩

theorem protected_extension (tr : HasTree M E H) (s : A ⊆ E) :
    ∃ Z, A ⊆ Z ∧ Z ⊆ E ∧ n Z ≤ (1 + n A) * wholeBound H ∧
      ∀ (L : Mat α) (Q J : S α), Disj E Q → J ⊆ Q → EqOn L M E →
        (L ／ A) Q = (L ／ E) Q → ∀ t, t ≤ (H : Int) →
         Lifts (L ／ J) (Z ∪ (Q \ J)) (E ∪ (Q \ J)) t := by
  obtain ⟨Z,p,q⟩ := protected_restriction tr s
  refine ⟨Z,p.marks,p.sub,q,?_⟩
  intro L Q J dis a ext flat t b
  exact p.lift _ _ (compatible_extension dis ext flat a) t b

end Depth.Oracle
