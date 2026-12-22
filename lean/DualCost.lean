/-
Complementary rank as a way to specify instances of the lower bound.
No assumption that the ground type outside the displayed set is empty.
-/
import Binary
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}
variable {f : S α → Int} {a b c p q : Int} {g m l : Nat}


def DualRank (M : Mat α) (E : S α) (f : S α → Int) :=
  ∀ X, X ⊆ E → n X - loss M E X = f X

theorem DualRank.total (d : DualRank M E f) : M E = n E - f E := by
  have z := d E (sub_refl _)
  unfold loss at z
  rw [show E \ E = ∅ by sets,M.zero] at z
  omega

theorem DualRank.side (d : DualRank M E f) (dj : Disj A B) (e : A ∪ B = E) :
    DualRank (M ／ B) A f := by
  intro X s
  rw [private_loss M dj X,e,show A ∩ X = X by sets]
  exact d X (by sets)

theorem DualRank.onSubset (d : DualRank M E f) (s : A ⊆ E) :
    DualRank (M ／ (E \ A)) A f :=
  d.side (sd_disj _ _).sym (split_un' s)

theorem DualRank.cost (d : DualRank M E f) (dj : Disj A B) (e : A ∪ B = E) :
    connect M A B = f A + f B - f E := by
  have l := (d.side dj e).total
  have r := (d.side dj.sym (by rw [un_comm,e])).total
  have z := d.total
  have c := dj.add
  rw [con_r,un_comm,e] at l
  rw [con_r,e] at r
  unfold connect
  rw [e] at c ⊢
  omega

theorem DualRank.le (d : DualRank M E f) : f E ≤ n E := by
  have := d.total
  have := M.nonneg E
  omega

theorem HasTree.zero_rank (h : HasTree M E 0) : M E = 0 := by
  obtain ⟨R,F,v,s⟩ := h
  by_cases e : R = ∅
  · rw [← v.size,e,n_zero]
  obtain ⟨i,m⟩ := nonempty.mp e
  obtain ⟨x,a,b⟩ := v.share.edge_hits m
  have y : i ∈ above R F {x} := ⟨m,one_sub b⟩
  have := n_pos (nonempty_of y)
  have := s.2 a
  omega

def pairRank (X : S α) := min 2 (n X)

def pairSize : Nat → Int
  | 0 => 2
  | 1 => 3
  | t+2 => 2 * pairSize t

theorem pair_step (u : Nat) : 1 + pairSize u ≤ pairSize (u+1) := by
  match u with
  | 0 => decide
  | 1 => decide
  | v+2 =>
    rw [pairSize.eq_3 v,pairSize.eq_3 (v+1)]
    have := pair_step v
    omega

theorem pair_even (u : Nat) : pairSize (2*u) = 2 * (2 : Int)^u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    rw [Nat.mul_succ,pairSize,ih,Int.pow_succ]
    omega

theorem pair_min (u : Nat) : 2 ≤ pairSize u := by
  induction u with
  | zero => decide
  | succ u ih => have := pair_step u; omega

theorem pair_bound {M : Mat α} {E : S α} {m : Nat} (d : DualRank M E pairRank) (s : HasTree M E (m : Int)) :
    n E ≤ pairSize m := by
  by_cases z : n E ≤ 2
  · exact Int.le_trans z (pair_min _)
  obtain ⟨A,B,an,bn,dj,e,l,r⟩ := split_witness s (by omega)
  have c := d.cost dj e
  have q := dj.add
  rw [e] at q
  have p := n_pos an
  have y := n_pos bn
  have u := d.side dj e
  have v := d.side dj.sym (by rw [un_comm,e])
  have nl := l.nonneg
  unfold pairRank at c
  by_cases le : n A = 1 ∨ n B = 1
  · have val : connect M A B = 1 := by omega
    have eq : pairSize m = pairSize (m-1+1) := by rw [Nat.sub_add_cancel (by omega)]
    have step := pair_step (m-1)
    cases le with
    | inl h =>
      have := pair_bound (m := m-1) v (r.mono (by omega))
      omega
    | inr h =>
      have := pair_bound (m := m-1) u (l.mono (by omega))
      omega
  · have val : connect M A B = 2 := by omega
    have a := pair_bound (m := m-2) u (l.mono (by omega))
    have b := pair_bound (m := m-2) v (r.mono (by omega))
    have eq : pairSize m = 2 * pairSize (m-2) := by
      have h := pairSize.eq_3 (m-2)
      rw [show (m-2).succ.succ = m by omega] at h
      exact h
    omega
termination_by m
decreasing_by all_goals omega


theorem pair_fits (d : DualRank M E pairRank) (eq : n E = 2 * (2 : Int)^m) :
    HasTree M E (2*(m : Int)) := by
  induction m generalizing M E with
  | zero =>
    have z := d.total
    unfold pairRank at z
    simp at eq
    exact (tree_zero (M := M) (E := E) (by omega)).mono (by omega)
  | succ k ih =>
    rw [Int.pow_succ] at eq
    have pos := pow_two_bigger k
    obtain ⟨A,s,l⟩ := subset_size E (2 * (2 : Int)^k) (by omega) (by omega)
    let B := E \ A
    have r : n B = 2 * (2 : Int)^k := by unfold B; rw [n_sd s]; omega
    have dj : Disj A B := (sd_disj _ _).sym
    have e : A ∪ B = E := split_un' s
    have v := prefix_join dj (ih (d.side dj e) l) (ih (d.side dj.sym (by rw [un_comm,e])) r)
    have z := d.cost dj e
    unfold pairRank at z
    rw [e] at v
    exact v.mono (by omega)

/-- Tiny dual ranks in a restriction can be tested with no global dual operator. -/
theorem small_pair (d : DualRank M E f) (s : X ⊆ E)
    (eq : ∀ Y, Y ⊆ X → f Y = pairRank Y) (t : HasTree M E (m : Int)) :
    n X ≤ pairSize m := by
  have u := d.onSubset s
  have tr := t.contract (sub_sd E X)
  rw [show E \ (E \ X) = X by sets] at tr
  exact pair_bound (fun Y a => (u Y a).trans (eq Y a)) tr

end Depth.Oracle
