/-
Uniform weighted restriction bound with protected labels. For a reduced
instance, bound every contracted side by strong induction on its budget.
-/
import Sides
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H : Nat}

def rate (H : Nat) := 8 * quota H
def loadBound (H h b : Nat) := rate H ^ h * (4 : Int)^b
def wholeBound (H : Nat) := quota H * rate H ^ H

theorem rate_min (H : Nat) : 1 ≤ rate H := by
  have := quota_min H
  unfold rate; omega

theorem load_pos (H h b : Nat) : 0 < loadBound H h b := by
  have := rate_min H
  exact Int.mul_pos (Int.pow_pos (by omega)) (Int.pow_pos (by decide))

theorem powers_above_one (p : 1 ≤ d) (k : Nat) (g : 0 < k) :
    d ≤ d^k := by
  cases k with
  | zero => omega
  | succ m =>
    have v := Int.mul_le_mul_of_nonneg_right
      (show 1 ≤ d^m by have := Int.pow_pos (m := m) (show 0 < d by omega); omega)
      (show 0 ≤ d by omega)
    rw [Int.pow_succ]; rwa [Int.one_mul] at v

theorem pay_rate (H h k b : Nat) (g : 0 < k) :
    2 * quota H * loadBound H h (b+k) ≤ loadBound H (h+k) b := by
  have w := powers_above_one (show 1 ≤ 2 * quota H by have := quota_min H; omega) k g
  have z : rate H ^ k = (2 * quota H)^k * (4 : Int)^k := by
    rw [← Int.mul_pow,show 2 * quota H * 4 = rate H by unfold rate; omega]
  calc
    _ ≤ (2 * quota H)^k * loadBound H h (b+k) :=
      Int.mul_le_mul_of_nonneg_right w (Int.le_of_lt (load_pos H h _))
    _ = loadBound H (h+k) b := by
      unfold loadBound
      rw [Int.pow_add, Int.pow_add, z]
      ac_rfl

theorem combine_cost (H h k b : Nat) (g : 0 < k) {p q : Int}
    (z : 0 ≤ p) (v : 0 ≤ q) :
    (1+p) * (quota H * loadBound H h (b+k)) +
    (1+q) * (quota H * loadBound H h (b+k)) ≤
    (1+(p+q)) * loadBound H (h+k) b := by
  rw [← Int.add_mul]
  calc
    _ ≤ ((1+(p+q))*2) * (quota H * loadBound H h (b+k)) :=
      Int.mul_le_mul_of_nonneg_right (by omega)
        (Int.mul_nonneg (quota_nn H) (Int.le_of_lt (load_pos H h _)))
    _ = (1+(p+q)) * (2 * quota H * loadBound H h (b+k)) := by ac_rfl
    _ ≤ _ := Int.mul_le_mul_of_nonneg_left (pay_rate H h k b g) (by omega)

/-- Use the actual shared rank as a weight, retaining the smaller
component bound as the premise of the selection inequality. -/
theorem Reduced.side_bound (red : Reduced M E A H)
    (X : S α) (h b : Nat) (s : X ⊆ E)
    (tr : HasTree (M ／ (E \ X)) X h) (bd : edgeCost M E X ≤ (b : Int)) :
    n X ≤ (1+n (X ∩ A)) * (quota H * loadBound H h b) := by
  have a := quota_min H
  have n0 := n_nonneg (X ∩ A)
  have crit : quota H + 2*n (X ∩ A) ≤ (1+n (X ∩ A))*quota H := by
    have u := Int.mul_le_mul_of_nonneg_left a n0
    rw [Int.add_mul,Int.one_mul]; omega
  rw [← Int.mul_assoc (1 + n (X ∩ A))]
  refine Int.le_trans ?_ (Int.mul_le_mul_of_nonneg_right crit (Int.le_of_lt (load_pos H h b)))
  have pos : 0 ≤ rate H ^ h := Int.pow_nonneg (by have := rate_min H; omega)
  refine red.by_components s pos b bd ?_
  intro C comp j small
  change n C ≤ (1+n (C ∩ A)) * loadBound H h j
  by_cases tiny : n C ≤ 1
  · have one := Int.mul_le_mul_of_nonneg_right
      (show 1 ≤ 1+n (C ∩ A) by have := n_nonneg (C ∩ A); omega) (Int.le_of_lt (load_pos H h j))
    rw [Int.one_mul] at one
    have := load_pos H h j
    omega
  have c := sub_trans comp.1.1 s
  have eq := (summ_side s comp.1).symm
  have ct := (tr.restrict comp.1.1).eqOn eq
  have conn := (comp_eqOn ⟨Components.summ_self _ _,comp.2⟩ eq).2
  obtain ⟨P,Q,p,q,dj,part,left,right⟩ := split_witness ct (by omega)
  let k := connect (M ／ (E \ C)) P Q
  have kp : 0 < k := positive_split conn p q dj part
  have fit : 0 ≤ (h : Int) - k := left.nonneg
  let r := k.toNat
  have pr : 0 < r := by unfold r; omega
  have st : r ≤ h := by unfold r; omega
  have val : k = (r : Int) := by unfold r; omega
  have ps : P ⊆ C := by sets
  have qs : Q ⊆ C := by sets
  have bp := side_cost M c dj part
  have bq := side_cost M c dj.sym (show Q ∪ P = C by sets)
  rw [show connect (M ／ (E \ C)) Q P = k by
    unfold connect k; unfold connect; rw [un_comm]; omega] at bq
  change edgeCost M E P ≤ edgeCost M E C + k at bp
  change HasTree _ _ ((h : Int) - k) at left right
  have lc : M ／ (E \ C) ／ Q = M ／ (E \ P) := by
    have u := subside M c ps
    rwa [show C \ P = Q by sets] at u
  have rc : M ／ (E \ C) ／ P = M ／ (E \ Q) := by
    have u := subside M c qs
    rwa [show C \ Q = P by sets] at u
  rw [lc] at left
  rw [rc] at right
  have lt := Reduced.side_bound red P (h-r) (j+r) (sub_trans ps c)
    (left.mono (by omega)) (by omega)
  have rt := Reduced.side_bound red Q (h-r) (j+r) (sub_trans qs c)
    (right.mono (by omega)) (by omega)
  have total := combine_cost H (h-r) r j pr (n_nonneg (P ∩ A)) (n_nonneg (Q ∩ A))
  have sum := (dj.shrink (show P ∩ A ⊆ P by sets) (show Q ∩ A ⊆ Q by sets)).add
  rw [show (P ∩ A) ∪ (Q ∩ A) = C ∩ A by sets] at sum
  rw [← sum,Nat.sub_add_cancel st] at total
  have count := dj.add
  rw [part] at count
  omega
termination_by h
decreasing_by all_goals omega

theorem wholeBound_eq (H : Nat) :
    wholeBound H = (2 * (H : Int) + 3) * (8 * (2 * (H : Int) + 3))^H := by
  have q : quota H = 2 * (H : Int) + 3 := by unfold quota; omega
  unfold wholeBound rate
  rw [q]

theorem Reduced.universal (red : Reduced M E A H) :
    n E ≤ (1+n A) * wholeBound H := by
  have z : E \ E = ∅ := by sets
  have b : edgeCost M E E = 0 := by simp [edgeCost,z]
  have tr : HasTree (M ／ (E \ E)) E H := by rw [z,con_nil]; exact red.tree
  have val := red.side_bound E H 0 (sub_refl _) tr (by omega)
  rw [show E ∩ A = A by have := red.marks; sets] at val
  simpa [loadBound,wholeBound] using val

theorem Critical.universal (crit : Critical M E H) : n E ≤ wholeBound H := by
  have red : Reduced M E ∅ H := by
    refine ⟨empty_sub _,crit.1.1,?_⟩
    intro Z p
    apply Classical.byContradiction
    intro miss
    obtain ⟨t,q,v⟩ := crit.2 Z p.sub miss
    have c : Compatible M M E ∅ ∅ :=
      ⟨by sets,fun _ _ _ _ => Int.le_refl _,fun _ _ _ => by rw [un_empty]; exact EqOn.refl _ _⟩
    have lift := p.lift M ∅ c t (Int.le_of_lt q)
    rw [un_empty,un_empty] at lift
    have := crit.1.2 _ (lift.height v)
    omega
  simpa using red.universal

theorem short_restriction (opt : Exact M E H) :
    ∃ X, X ⊆ E ∧ Exact M X H ∧ Critical M X H ∧ n X ≤ wholeBound H := by
  obtain ⟨X,s,t,crit,_⟩ := bounded_restriction opt
  exact ⟨X,s,t,crit,crit.universal⟩

theorem short_obstruction (bad : MinimalMinor M E H) :
    Exact M E ((H+1 : Nat) : Int) ∧ n E ≤ wholeBound (H+1) := by
  have depth := (obstruction bad).1
  have crit : Critical M E (H+1) := by
    refine ⟨depth,?_⟩
    intro X a w
    obtain ⟨j,p,q⟩ := not_sub (show ¬ E ⊆ X from fun r => w (sub_anti a r))
    exact ⟨H,by omega, (bad.2 j p).1.restrict (by sets)⟩
  exact ⟨depth,crit.universal⟩
end Depth.Oracle
