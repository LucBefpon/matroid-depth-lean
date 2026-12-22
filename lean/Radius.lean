/-
Bookkeeping for split search. All local rank tests with at most h
outside labels are covered by the original exchange table of radius t.
-/
import Residual
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


def reserveCount (M : Mat α) (E D X : S α) := n (D ∩ X) - (M ／ (E \ X)) X

theorem reserveCount_eq (b : Basis M E D) (s : X ⊆ E) :
    reserveCount M E D X = M (E \ X) - n (D ∩ (E \ X)) := by
  have a := b.1
  have d : Disj (D ∩ X) (D ∩ (E \ X)) := by sets
  have z := d.add
  rw [show (D ∩ X) ∪ (D ∩ (E \ X)) = D by sets,b.size] at z
  unfold reserveCount
  rw [con_r,split_un s]
  omega

theorem reserveCount_nn (b : Basis M E D) (s : X ⊆ E) : 0 ≤ reserveCount M E D X := by
  have i := b.2.1.sub (show D ∩ (E \ X) ⊆ D by sets)
  have := M.mono (show D ∩ (E \ X) ⊆ E \ X by sets)
  unfold Indep at i
  rw [reserveCount_eq b s]
  omega

theorem basis_below (b : Basis M E D) (s : X ⊆ E) :
    ∃ C, C ⊆ D ∩ X ∧ Basis (M ／ (E \ X)) X C := by
  obtain ⟨C,c⟩ := basis (M ／ (E \ X)) (D ∩ X)
  have a := b.1
  have inc := M.mono (show D ⊆ (E \ X) ∪ (D ∩ X) by sets)
  have up := M.mono (show (E \ X) ∪ (D ∩ X) ⊆ E by sets)
  refine ⟨C,c.1,sub_trans c.1 (by sets),c.2.1,c.2.2.trans ?_⟩
  rw [con_r,con_r,split_un s,b.2.2] at * <;> omega

theorem basis_after (b : Basis M E D) (s : U ⊆ E) (u : Basis M U (D ∩ U)) :
    Basis (M ／ U) (E \ U) (D \ U) := by
  have ds := b.1
  have z := M.mono (show D ⊆ U ∪ (D \ U) by sets)
  have y := M.mono (show U ∪ (D \ U) ⊆ E by sets)
  have card := (sd_disj D U).shrink (sub_refl _) (show D ∩ U ⊆ U by sets)
  have eq := card.add
  rw [show D \ U ∪ D ∩ U = D by sets,b.size,u.size] at eq
  rw [b.2.2] at z
  refine ⟨by sets,?_,?_⟩
  · unfold Indep
    rw [con_r]
    omega
  · rw [con_r,con_r,split_un' s]
    omega

theorem reserveCount_split (M : Mat α) (D : S α) (s : X ⊆ E)
    (dj : Disj A B) (eq : A ∪ B = X) :
    reserveCount M E D A + reserveCount M E D B =
      reserveCount M E D X + connect (M ／ (E \ X)) A B := by
  have part := (show Disj (D ∩ A) (D ∩ B) by sets).add
  rw [show (D ∩ A) ∪ (D ∩ B) = D ∩ X by sets] at part
  have a : A ⊆ E := by sets
  have b : B ⊆ E := by sets
  unfold reserveCount connect
  rw [eq,con_r,con_r,con_r,con_r,con_r,split_un a,split_un b,split_un s,
       show (E \ X) ∪ A = E \ B by sets,show (E \ X) ∪ B = E \ A by sets]
  omega

theorem radius (b : Basis M E D) (s : X ⊆ E) (y : Y ⊆ X)
    (room : reserveCount M E D X ≤ t-h) (small : n (Y \ D) ≤ h) :
    M ((E \ X) ∪ Y) - n (D ∩ ((E \ X) ∪ Y)) ≤ t := by
  have g := M.subadd (E \ X) Y
  have cy := M.card Y
  have ds : Disj (D ∩ (E \ X)) (D ∩ Y) := by sets
  have eq := ds.add
  rw [show (D ∩ (E \ X)) ∪ (D ∩ Y) = D ∩ ((E \ X) ∪ Y) by sets] at eq
  have split := ((sd_disj Y D).shrink (sub_refl _) (show D ∩ Y ⊆ D by sets)).add
  rw [show (Y \ D) ∪ D ∩ Y = Y by sets] at split
  rw [reserveCount_eq b s] at room
  omega

theorem local_table (b : Basis M E D) (s : X ⊆ E) (y : Y ⊆ X)
    (room : reserveCount M E D X ≤ t-h) (small : n (Y \ D) ≤ h) (k : Int) :
    k ≤ M ((E \ X) ∪ Y) - n (D ∩ ((E \ X) ∪ Y)) ↔
    k ≤ 0 ∨ (k ≤ t ∧ Swap M D ((E \ X) ∪ Y) k) := by
  have r := radius b s y room small
  have d : (E \ X) ∪ Y ⊆ E := by sets
  have l := b.2.1.sub (show D ∩ ((E \ X) ∪ Y) ⊆ D by sets)
  have lower := M.mono (show D ∩ ((E \ X) ∪ Y) ⊆ (E \ X) ∪ Y by sets)
  unfold Indep at l
  by_cases z : k ≤ 0
  · omega
  · rw [swap_iff b d _ (by omega)]
    omega


theorem positive_cut (c : Conn M (A ∪ B)) (dj : Disj A B)
    (a : A ≠ ∅) (b : B ≠ ∅) : 0 < connect M A B := by
  apply Int.lt_of_not_ge
  intro no
  unfold connect at no
  have sm : Summ M (A ∪ B) A := by
    apply (summ_iff (sub_left _ _)).mpr
    rw [show (A ∪ B) \ A = B by sets]
    omega
  have := c.2 sm a
  sets

/-- All discrete choices in a connected search step. Cost n P
is paid exactly once. The algorithm may take any matching completion. -/
theorem fast_iff (c : Conn M E) (many : 1 < n E) (b : Basis M E D)
    (f : ∀ i, i ∈ E \ D → Fund M D i (F i)) :
    HasTree M E t ↔
      ∃ P U V, P ⊆ E \ D ∧ 0 < n P ∧ n P ≤ t ∧
      Disj U V ∧ U ∪ V = joined F P ∧ Indep M U ∧ Indep M V ∧
      n U ≤ n P * (2 : Int)^(t - n P).toNat ∧
      n V ≤ n P * (2 : Int)^(t - n P).toNat ∧
      (∃ A B, Disj A B ∧ A ∪ B = E ∧ Tight M U V A B) ∧
      ∀ A B, Disj A B → A ∪ B = E → Tight M U V A B →
        HasTree (M ／ B) A (t - n P) ∧ HasTree (M ／ A) B (t - n P) := by
  constructor
  · intro h
    obtain ⟨A,B,a,u,dj,eq,p,q⟩ := split_witness h many
    subst E
    have pos := positive_cut c dj a u
    have room := p.nonneg
    let H := (t - connect M A B).toNat
    have e : (H : Int) = t - connect M A B := Int.toNat_of_nonneg room
    have p' : HasTree (M ／ B) A H := by rwa [e]
    have q' : HasTree (M ／ A) B H := by rwa [e]
    obtain ⟨P,s,k,prop⟩ := split_seed b dj f p' q'
    obtain ⟨z,ind,free,ti,left,right⟩ := prop
    rw [show H = (t - n P).toNat by rw [k]] at left right
    refine ⟨P,joined F P ∩ A,joined F P ∩ B,s,by omega,by omega,by sets,
      by sets,ind,free,left,right,⟨A,B,dj,rfl,ti⟩,?_⟩
    intro X Y dis same v
    rw [k]
    exact any_completion dj dis same.symm ti v p q
  · rintro ⟨P,U,V,s,_,_,dj,eq,i,j,_,_,⟨A,B,dis,u,g⟩,ok⟩
    obtain ⟨p,q⟩ := ok A B dis u g
    obtain ⟨_,id,ba,_⟩ := fund_union b f s
    have card : n (joined F P \ D) = n P := congrArg n id
    have count : n (D ∩ joined F P) = M (joined F P) := ba.size
    have split := (sd_disj (joined F P) D).shrink (sub_refl _)
      (show D ∩ joined F P ⊆ D by sets)
    have ad := split.add
    rw [show joined F P \ D ∪ D ∩ joined F P = joined F P by sets] at ad
    have h := prefix_join dis p q
    rw [u,← g.cost] at h
    refine h.mono ?_
    have card' := dj.add
    unfold connect
    rw [eq,i,j]
    rw [eq] at card'
    omega

theorem split_payment (k h : Nat) :
    (k : Int) * (2 : Int)^h ≤ (2 : Int)^(k+h) - (2 : Int)^h := by
  have nn : 0 ≤ (2 : Int)^h := by have := pow_two_bigger h; omega
  have w := Int.mul_le_mul_of_nonneg_right (pow_two_bigger k) nn
  rw [Int.add_mul,Int.one_mul,← Int.pow_add] at w
  omega

end Depth.Oracle
