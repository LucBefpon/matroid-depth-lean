/-
Locating a strict reduction by following a single oversized side.
The split used at a connected component may be any feasible one.
No private depth optimum occurs in the descent predicate.
-/
import Protected
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H g l a b k : Nat}

theorem load_mono (H g : Nat) (u : a ≤ b) : loadBound H g a ≤ loadBound H g b := by
  have z := Int.pow_pos (m := b-a) (show (0 : Int) < 4 by decide)
  have f := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (4 : Int)^(b-a) by omega)
    (show 0 ≤ (4 : Int)^a from Int.pow_nonneg (by decide))
  rw [Int.mul_one,← Int.pow_add,show a+(b-a)=b by omega] at f
  exact Int.mul_le_mul_of_nonneg_left f (Int.pow_nonneg (by have := rate_min H; omega))

theorem load_bounded (u : g+b ≤ H) : loadBound H g b ≤ rate H^H := by
  have z : 4 ≤ rate H := by unfold rate; have := quota_min H; omega
  have f : (4 : Int)^b ≤ rate H^b := by
    clear u
    induction b with
    | zero => simp
    | succ b ih =>
      rw [Int.pow_succ,Int.pow_succ]
      exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih (by decide))
        (Int.mul_le_mul_of_nonneg_left z (Int.pow_nonneg (by omega)))
  have a := Int.mul_le_mul_of_nonneg_left f
    (show 0 ≤ rate H^g by exact Int.pow_nonneg (by omega))
  have b' := Int.pow_pos (m := H-(g+b)) (show 0 < rate H by omega)
  have c := Int.mul_le_mul_of_nonneg_left (show 1 ≤ rate H^(H-(g+b)) by omega)
    (show 0 ≤ rate H^(g+b) from Int.pow_nonneg (by omega))
  rw [← Int.pow_add] at a
  rw [Int.mul_one,← Int.pow_add,show g+b+(H-(g+b)) = H by omega] at c
  exact Int.le_trans a c

structure Oversize (M : Mat α) (E A : S α) (H : Nat) (X : S α) (g : Nat) : Prop where
  sub : X ⊆ E
  tree : HasTree (M ／ (E \ X)) X g
  width : edgeCost M E X + g ≤ (H : Int)
  big : (1+n (X ∩ A)) * (quota H * loadBound H g (edgeCost M E X).toNat) < n X

def Fits (M : Mat α) (E A : S α) (H g : Nat) (Y : S α) :=
  n Y ≤ (1+n (Y ∩ A)) * loadBound H g (edgeCost M E Y).toNat

theorem Oversize.root (tr : HasTree M E H) (s : A ⊆ E)
    (huge : (1+n A)*wholeBound H < n E) : Oversize M E A H E H := by
  have z : E \ E = ∅ := by sets
  have cost : edgeCost M E E = 0 := by simp [edgeCost,z]
  refine ⟨sub_refl _,by rwa [z,con_nil],by omega,?_⟩
  rw [show E ∩ A = A by sets,cost]
  simpa [loadBound,wholeBound] using huge


structure FeasibleParts (M : Mat α) (E C P Q : S α) (g k : Nat) : Prop where
  dj : Disj P Q
  eq : P ∪ Q = C
  pos : 0 < k
  pay : k ≤ g
  cost : connect (M ／ (E \ C)) P Q = (k : Int)
  left : HasTree (M ／ (E \ P)) P (g-k : Nat)
  right : HasTree (M ／ (E \ Q)) Q (g-k : Nat)

theorem Oversize.find_split (o : Oversize M E A H X g)
    (cp : Comp (M ／ (E \ X)) X C) (bad : ¬Fits M E A H g C) :
    ∃ P Q k, FeasibleParts M E C P Q g k := by
  have many : 1 < n C := by
    have p := load_pos H g (edgeCost M E C).toNat
    have l := Int.mul_le_mul_of_nonneg_right
      (show 1 ≤ 1+n (C ∩ A) by have := n_nonneg (C ∩ A); omega) (Int.le_of_lt p)
    rw [Int.one_mul] at l
    unfold Fits at bad
    omega
  have c := sub_trans cp.1.1 o.sub
  have eq := (summ_side o.sub cp.1).symm
  have ct := (o.tree.restrict cp.1.1).eqOn eq
  have conn := (comp_eqOn ⟨Components.summ_self _ _,cp.2⟩ eq).2
  obtain ⟨P,Q,p,q,dj,part,left,right⟩ := split_witness ct many
  let k := connect (M ／ (E \ C)) P Q
  have kp : 0 < k := positive_split conn p q dj part
  have fit : 0 ≤ (g : Int) - k := left.nonneg
  have lc := subside M c (show P ⊆ C by sets)
  have rc := subside M c (show Q ⊆ C by sets)
  rw [show C \ P = Q by sets] at lc
  rw [show C \ Q = P by sets] at rc
  rw [lc] at left
  rw [rc] at right
  refine ⟨P,Q,k.toNat,dj,part,by omega,by omega,?_,?_,?_⟩
  · change k = (k.toNat : Int); omega
  · exact left.mono (by change (g:Int)-k ≤ ↑(g-k.toNat); omega)
  · exact right.mono (by change (g:Int)-k ≤ ↑(g-k.toNat); omega)


theorem FeasibleParts.flip (s : FeasibleParts M E C P Q g k) :
    FeasibleParts M E C Q P g k := by
  refine ⟨s.dj.sym,by rw [un_comm,s.eq],s.pos,s.pay,?_,s.right,s.left⟩
  have := s.cost
  unfold connect at this ⊢
  rw [un_comm]
  omega

theorem Oversize.step_bound (o : Oversize M E A H X g)
    (cp : Comp (M ／ (E \ X)) X C) (s : FeasibleParts M E C P Q g k)
    (sm : ¬Oversize M E A H P (g-k)) :
    n P ≤ (1+n (P ∩ A)) * (quota H * loadBound H (g-k) ((edgeCost M E C).toNat+k)) := by
  have c := sub_trans cp.1.1 o.sub
  have a := s.eq
  have sub : P ⊆ E := by sets
  have bp := side_cost M c s.dj a
  rw [s.cost] at bp
  have w := summ_cost o.sub cp.1
  have width := o.width
  have kn := s.pay
  have u := load_mono H (g-k) (show (edgeCost M E P).toNat ≤ (edgeCost M E C).toNat+k by omega)
  have t := Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_left u (quota_nn H))
    (show 0 ≤ 1+n (P ∩ A) by have := n_nonneg (P ∩ A); omega)
  apply Int.le_trans _ t
  exact Int.le_of_not_gt (fun z => sm ⟨sub,s.left,by omega,z⟩)

/-- For every feasible split of an oversized component, one side
fails the size bound, with a strictly smaller remaining budget. -/
theorem Oversize.descend (o : Oversize M E A H X g)
    (cp : Comp (M ／ (E \ X)) X C) (bad : ¬Fits M E A H g C)
    (s : FeasibleParts M E C P Q g k) :
    Oversize M E A H P (g-k) ∨ Oversize M E A H Q (g-k) := by
  apply Classical.byContradiction
  intro h
  have l := o.step_bound cp s (fun b => h (Or.inl b))
  have r := o.step_bound cp s.flip (fun b => h (Or.inr b))
  have total := combine_cost H (g-k) k (edgeCost M E C).toNat s.pos
    (n_nonneg (P ∩ A)) (n_nonneg (Q ∩ A))
  have sum := (s.dj.shrink (show P ∩ A ⊆ P by sets) (show Q ∩ A ⊆ Q by sets)).add
  have part := s.eq
  rw [show (P ∩ A) ∪ (Q ∩ A) = C ∩ A by sets] at sum
  rw [← sum,Nat.sub_add_cancel s.pay] at total
  have count := s.dj.add
  rw [part] at count
  unfold Fits at bad
  omega

theorem Oversize.locate {X : S α} {g : Nat} (o : Oversize M E A H X g) :
    ∃ Y l, l ≤ g ∧ Oversize M E A H Y l ∧
      ∀ C, Comp (M ／ (E \ Y)) Y C → Fits M E A H l C := by
  by_cases good : ∀ C, Comp (M ／ (E \ X)) X C → Fits M E A H g C
  · exact ⟨X,g,Nat.le_refl _,o,good⟩
  obtain ⟨C,v⟩ := Classical.not_forall.mp good
  have cp := Classical.byContradiction (fun n => v (fun c => False.elim (n c)))
  have bad := fun p => v (fun _ => p)
  obtain ⟨P,Q,k,s⟩ := o.find_split cp bad
  have p := s.pos
  have t := s.pay
  rcases o.descend cp bad s with q|q
  · obtain ⟨Y,l,b,a⟩ := q.locate
    exact ⟨Y,l,by omega,a⟩
  · obtain ⟨Y,l,b,a⟩ := q.locate
    exact ⟨Y,l,by omega,a⟩
termination_by g

end Depth.Oracle
