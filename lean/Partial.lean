/-
Completing a partial split without increasing its connectivity.
Along such completions residual ranks are invariant.
-/
import Guide
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


theorem connect_symm (M : Mat α) (A B : S α) : connect M A B = connect M B A := by
  unfold connect
  rw [un_comm]
  omega

theorem connect_expand (M : Mat α) (p : P ⊆ A) (q : Q ⊆ B) :
    connect M P Q ≤ connect M A B := by
  have left := con_anti M q P
  have right := con_anti M p B
  rw [con_r, con_r, un_comm Q P, un_comm B P] at left
  rw [con_r, con_r] at right
  unfold connect
  omega

/-- P and Q already account for the full cost of splitting A from B. -/
structure Tight (M : Mat α) (P Q A B : S α) : Prop where
  le : P ⊆ A
  ri : Q ⊆ B
  cost : connect M P Q = connect M A B

theorem Tight.symm (s : Tight M P Q A B) : Tight M Q P B A :=
  ⟨s.ri,s.le,by rw [connect_symm, s.cost, connect_symm]⟩

theorem Tight.skew (s : Tight M P Q A B) : Skew (M ／ P) A B := by
  have lo := connect_expand M (sub_refl P) s.ri
  have hi := connect_expand M s.le (sub_refl B)
  have eq := s.cost
  unfold connect at lo hi eq
  unfold Skew
  rw [con_r,con_r,con_r,un_of_sub s.le,un_of_sub (sub_trans s.le (sub_left A B))]
  omega

theorem Tight.full_skew (s : Tight M P Q A B) : Skew (M ／ (P ∪ Q)) A B := by
  have l := s.le
  have r := s.ri
  have a := s.skew
  have b := s.symm.skew
  unfold Skew at *
  simp only [con_r] at *
  rw [show P ∪ A = A by sets,show P ∪ (A ∪ B) = A ∪ B by sets] at a
  rw [show Q ∪ B = B by sets,show Q ∪ (B ∪ A) = A ∪ B by sets] at b
  have c := s.cost
  unfold connect at c
  rw [show P ∪ Q ∪ A = Q ∪ A by sets,show P ∪ Q ∪ B = P ∪ B by sets,
    show P ∪ Q ∪ (A ∪ B) = A ∪ B by sets]
  omega

theorem Tight.side (s : Tight M P Q A B) : EqOn (M ／ (P ∪ Q)) (M ／ P) A := by
  have a := (s.skew.symm.sub s.ri (sub_refl A)).eqOn
  rwa [con_con] at a

theorem Tight.cross (s : Tight M P Q A B) : EqOn (M ／ A) (M ／ P) B := by
  have a := s.skew.eqOn
  rwa [con_con,un_of_sub s.le] at a

theorem Tight.residual (s : Tight M P Q A B) (inc : X ⊆ A ∪ B) :
    connect M (P ∪ X) (Q ∪ X) = connect M (A ∪ X) (B ∪ X) := by
  let Y := X ∩ A
  let Z := X ∩ B
  have y : Y ⊆ A := by unfold Y; sets
  have z : Z ⊆ B := by unfold Z; sets
  have yz : Y ∪ Z = X := by unfold Y Z; sets
  have a := s.skew.sub y z
  have b := s.symm.skew.symm.sub y z
  have c := s.full_skew.sub y z
  have d := s.side y
  have e := s.symm.side z
  rw [un_comm Q P] at e
  have f := s.cross z
  have g := s.symm.cross y
  have cost := s.cost
  unfold Skew at a b c
  rw [yz] at a b c
  rw [con_r,con_r] at f g
  rw [show A ∪ Z = A ∪ X by unfold Z; sets] at f
  rw [show B ∪ Y = B ∪ X by unfold Y; sets] at g
  simp only [con_r,connect] at *
  rw [show P ∪ X ∪ (Q ∪ X) = P ∪ Q ∪ X by sets,show A ∪ X ∪ (B ∪ X) = A ∪ B by sets]
  omega


/-- An assignment of components cannot cost more than the sum of
their individual ranks if the receiving sides have the specified gains. -/
theorem rank_assign {X Y W : S α} (p : Disj X Y) (eq : X ∪ Y = W)
    (rule : ∀ C, Comp M W C →
      (C ⊆ X ∧ N C = M C) ∨ (C ⊆ Y ∧ L C = M C)) :
    N X + L Y ≤ M W := by
  by_cases z : W = ∅
  · rw [show X = ∅ by sets,show Y = ∅ by sets,z,N.zero,L.zero,M.zero]
    omega
  obtain ⟨x,a⟩ := nonempty.mp z
  obtain ⟨C,m,c⟩ := exists_comp M a
  have full := c.1.eq
  have step := Ht.summ_sd c.1
  have next : ∀ D, Comp M (W \ C) D →
      (D ⊆ X \ C ∧ N D = M D) ∨ (D ⊆ Y \ C ∧ L D = M D) := by
    intro D h
    have sub := h.1.1
    rcases rule D ⟨Ht.summ_trans step h.1,h.2⟩ with ⟨l,k⟩ | ⟨r,k⟩
    · exact Or.inl ⟨by sets,k⟩
    · exact Or.inr ⟨by sets,k⟩
  have ih := rank_assign (show Disj (X \ C) (Y \ C) by sets)
    (show (X \ C) ∪ (Y \ C) = W \ C by sets) next
  rcases rule C c with ⟨a,b⟩ | ⟨a,b⟩
  · have upper := N.subadd C (X \ C)
    rw [split_un' a] at upper
    rw [show Y \ C = Y by sets] at ih
    omega
  · have upper := L.subadd C (Y \ C)
    rw [split_un' a] at upper
    rw [show X \ C = X by sets] at ih
    omega
termination_by (n W).toNat
decreasing_by
  have := n_lt (sub_sd W C) (show W \ C ≠ W by sets)
  have := n_nonneg (W \ C)
  omega

/-- Characterization of all completions by independent choices for
the components of the contraction by the two prescribed sides. -/
theorem tight_iff (dj : Disj A B) (p : P ⊆ A) (q : Q ⊆ B) :
    Tight M P Q A B ↔
    ∀ C, Comp (M ／ (P ∪ Q)) ((A ∪ B) \ (P ∪ Q)) C →
        (C ⊆ A \ P ∧ (M ／ P) C = (M ／ (P ∪ Q)) C) ∨
        (C ⊆ B \ Q ∧ (M ／ Q) C = (M ／ (P ∪ Q)) C) := by
  have eq : (A \ P) ∪ (B \ Q) = (A ∪ B) \ (P ∪ Q) := by sets
  constructor
  · intro t C comp
    have sk := t.full_skew.sub (sub_sd A P) (sub_sd B Q)
    have sm : Summ (M ／ (P ∪ Q)) ((A ∪ B) \ (P ∪ Q)) (A \ P) := by
      refine ⟨by sets,?_⟩
      rw [show ((A ∪ B) \ (P ∪ Q)) \ (A \ P) = B \ Q by sets]
      exact sk
    by_cases h : Hit C (A \ P)
    · have u := comp.inside sm h
      exact Or.inl ⟨u,(t.side (sub_trans u (sub_sd A P))).symm⟩
    · have u := comp.1.1
      have v : C ⊆ B \ Q := by sets
      have z := t.symm.side (sub_trans v (sub_sd B Q))
      rw [un_comm Q P] at z
      exact Or.inr ⟨v,z.symm⟩
  · intro rule
    have a := rank_assign (show Disj (A \ P) (B \ Q) by sets) eq rule
    rw [con_r,con_r,con_r,split_un' p,split_un' q,
      split_un' (show P ∪ Q ⊆ A ∪ B by sets)] at a
    have low := connect_expand M p q
    refine ⟨p,q,?_⟩
    unfold connect at *
    omega

/-- With a basis of a contracted component it suffices to test
one extra label at a time. -/
theorem test_assignment (p : P ⊆ U) (b : Basis (M ／ U) C D) :
    (M ／ P) C = (M ／ U) C ↔
        ∀ x, x ∈ C → (M ／ P) (D ∪ {x}) = n D := by
  have di := con_anti M p D
  have up := (M ／ P).card D
  have db : (M ／ P) D = n D := by have := b.2.1; unfold Indep at this; omega
  constructor
  · intro eq x m
    have a := (M ／ P).mono (sub_left D {x})
    have u := (M ／ P).mono (un_sub b.1 (one_sub m))
    rw [eq,← b.size] at u
    omega
  · intro test
    rw [covered_by (M := M ／ P) b.1 (fun i a => (test i a).trans db.symm),db,b.size]

end Depth.Oracle
