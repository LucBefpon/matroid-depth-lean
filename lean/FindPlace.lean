/-
Locate one bounded region having a small interface. The search only
uses the fundamental graph and elementary set operations.
-/
import Connector
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {j : Nat} {a : Link α} {i : α} {W : S α} {ws ds : List α} [DecidableEq α]

def linkTest (a : Link α) (ds ws : List α) (j : Nat) (i : α) : Bool :=
  !(ds.contains i) && ((j == 0) || ws.any (a i))

theorem linkTest_iff : i ∈ xs ∧ linkTest a ds ws j i = true ↔
    Connector a (labels ds) (labels ws) (labels xs) j i := by
  simp [linkTest,Connector,List.any_eq_true]

def locate (a : Link α) (ds : List α) (b : Int) (k : Nat) :
    Nat → Nat → List α → List α → List α → Option (List α × List α)
  | 0, _, _, _, _ => none
  | f+1, j, us, ws, xs =>
    match gather a xs b [] xs with
    | none => none
    | some (i,ys) =>
      if (ys.length : Int) ≤ 2*b+k then some (us,ys)
      else
        let cc := block a xs i
        match pick cc (linkTest a ds ws j) with
        | none => none
        | some y =>
          let w := neighbors a cc y
          locate a ds b k f (j+1) (us ++ w) w (minus cc (y::w))

variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H k : Nat}

variable {b : Int} {f : Nat}

/-- The output set, its interface and the two size requirements. -/
structure Place (a : Link α) (E D : S α) (b : Int) (k : Nat) (us xs : List α) : Prop where
  base : labels us ⊆ D
  path : n (labels us) ≤ (k : Int) * k
  names : us.Nodup
  close : Closed a (E \ labels us) (labels xs)
  nd : xs.Nodup
  big : b < n (labels xs)
  small : n (labels xs) ≤ 2*b + k

theorem locate_ok (g : Graph M E (labels ds) a) (cap : Cap M E k)
    (init : Trail M E (labels ds) a (labels us) (labels ws) (labels xs) j)
    (nd : xs.Nodup) (un : us.Nodup)
    (positive : 0 ≤ b) (big : b < n (labels xs))
    (past : n (labels us) ≤ (j : Int) * k) (jbound : j ≤ k)
    (fuel : k < f+j) (kpos : 0 < k) :
    ∃ u z, locate a ds b k f j us ws xs = some (u,z) ∧ Place a E (labels ds) b k u z := by
  induction f generalizing us ws xs j with
  | zero => omega
  | succ f ih =>
    obtain ⟨i,ys,eq,h⟩ := gather_first (a := a) nd positive big
    rw [locate,eq]
    simp only
    split
    · next w =>
      have box := Int.mul_le_mul_of_nonneg_right (show (j : Int) ≤ k by omega)
        (show (0 : Int) ≤ k by omega)
      exact ⟨_,_,rfl,init.base,Int.le_trans past box,un,init.close.chain h.closed,
        h.nd,h.above,by rw [labels_count h.nd]; exact w⟩
    · next large =>
      let cc := block a xs i
      have con : Single a (labels cc) := g.single nd h.mem
      have sub : Closed a (labels xs) (labels cc) := block_closed nd h.mem
      have high : b + k < n (labels cc) := by
        have := h.below
        have := labels_count h.nd
        unfold cc
        omega
      obtain ⟨y,ch⟩ := init.has g con sub (by omega)
      obtain ⟨m,c⟩ := linkTest_iff.mpr ch
      obtain ⟨z,p⟩ := pick_exists m c
      have ok := linkTest_iff.mp (pick_some p)
      have next := init.next g con sub ok
      have lim := init.bounds g cap sub ok
      let w := neighbors a cc z
      have jump_eq : labels (z::w) = jump a (labels cc) z := by rw [labels_cons,labels_near]; rfl
      have cnd : cc.Nodup := flood_nd nd (by rw [labels_single]; exact one_sub h.mem)
      have wn : w.Nodup := filter_nd cnd
      have du : Disj (labels us) (labels w) := by
        intro i ip iq
        exact (init.close.sub (sub.sub (filter_in iq))).2 ip
      have un' := join_nd un wn du
      have u' : n (labels (us ++ w)) ≤ ((j+1 : Nat) : Int) * k := by
        have q := n_mono (show labels w ⊆ jump a (labels cc) z by unfold w; rw [labels_near]; exact sub_left _ _)
        rw [labels_append,du.add,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
        omega
      have big' : b < n (labels (minus cc (z::w))) := by
        have inside : labels (z::w) ⊆ labels cc := by
          rw [labels_cons]
          exact un_sub filter_in (one_sub ok.1)
        rw [labels_minus,n_sd inside,jump_eq]
        omega
      have trail : Trail M E (labels ds) a (labels (us ++ w)) (labels w)
          (labels (minus cc (z::w))) (j+1) := by
        rw [labels_append,labels_minus,jump_eq]
        unfold w
        rw [labels_near]
        exact next
      have recur := ih trail (minus_nd _ cnd) un' big' u' (by omega) (by omega)
      rw [p]
      exact recur

def findPlace (r : List α → Int) (xs : List α) (b : Int) (k : Nat) :=
  let ds := basisOf r xs
  locate (links r ds) ds b k (k+1) 0 [] [] xs

theorem place_exists (a : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (cap : Cap M (labels xs) k) (kpos : 0 < k) (pos : 0 ≤ b) (big : b < n (labels xs)) :
    ∃ us zs, findPlace r xs b k = some (us,zs) ∧
      Place (graphOf r xs) (labels xs) (labels (basisOf r xs)) b k us zs := by
  have start := trail_zero M (labels xs) (labels (basisOf r xs)) (graphOf r xs)
  exact locate_ok (correct_graph a) cap (us := []) (ws := []) (by rw [labels_nil]; exact start)
    nd (by simp) pos big (by simp) (by omega) (by omega) kpos

end Depth.Oracle.Run
