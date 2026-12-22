/-
Check the proposed local region by ranks. A successful check is sound
whether or not the original instance has any short decomposition.
-/
import FindPlace
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable [DecidableEq α] {a : Link α}
variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}

def budget (H : Nat) : Nat := 2^H

def border (H : Nat) : Int := (budget H : Int) * budget H

def trigger (H : Nat) : Int := (1 + border H) * wholeBound H

def limit (H : Nat) : Int := border H + 2 * trigger H + budget H

omit [Ground α] [DecidableEq α] in
theorem small_nn (H : Nat) : 0 ≤ wholeBound H :=
  Int.mul_nonneg (quota_nn H) (Int.pow_nonneg (by have := rate_min H; omega))

omit [Ground α] [DecidableEq α] in
theorem border_nn (H : Nat) : 0 ≤ border H := Int.mul_nonneg (by omega) (by omega)

omit [Ground α] [DecidableEq α] in
theorem trigger_nn (H : Nat) : 0 ≤ trigger H :=
  Int.mul_nonneg (by have := border_nn H; omega) (small_nn H)

omit [Ground α] [DecidableEq α] in
theorem trigger_le (H : Nat) : trigger H ≤ limit H := by
  unfold limit
  have := border_nn H
  have := trigger_nn H
  omega

def goodBox (r : List α → Int) (xs : List α) (H : Nat) (us ys : List α) : Bool :=
  decide us.Nodup && decide ys.Nodup && incl us ys && incl ys xs &&
  decide ((1+(us.length : Int)) * wholeBound H < (ys.length : Int)) &&
  decide ((ys.length : Int) ≤ limit H) &&
  (r (us ++ minus xs ys) - r us == r xs - r ys)

structure Box (M : Mat α) (E : S α) (H : Nat) (us ys : List α) : Prop where
  names : us.Nodup
  nd : ys.Nodup
  base : labels us ⊆ labels ys
  sub : labels ys ⊆ E
  large : (1 + n (labels us)) * wholeBound H < n (labels ys)
  bound : n (labels ys) ≤ limit H
  rank : (M ／ labels us) (E \ labels ys) = (M ／ labels ys) (E \ labels ys)

theorem goodBox_iff (q : SoundRank M (labels xs) r) :
    goodBox r xs H us ys = true ↔ Box M (labels xs) H us ys := by
  simp only [goodBox,Bool.and_eq_true,decide_eq_true_eq,incl_iff,beq_iff_eq]
  have data (_a : us.Nodup) (_b : ys.Nodup) (s : labels us ⊆ labels ys)
      (z : labels ys ⊆ labels xs) :
      (M ／ labels us) (labels xs \ labels ys) = (M ／ labels ys) (labels xs \ labels ys) ↔
      r (us ++ minus xs ys) - r us = r xs - r ys := by
    rw [q _ (by rw [labels_append,labels_minus]; sets),q _ (sub_trans s z),
      q xs (sub_refl _),q ys z,labels_append,labels_minus,con_r,con_r,split_un' z]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨a,b⟩,s⟩,z⟩,big⟩,small⟩,v⟩
    exact ⟨a,b,s,z,by rwa [labels_count a,labels_count b],by rwa [labels_count b],
      (data a b s z).mpr v⟩
  · rintro ⟨a,b,s,z,big,small,v⟩
    rw [labels_count a,labels_count b] at big
    rw [labels_count b] at small
    exact ⟨⟨⟨⟨⟨⟨a,b⟩,s⟩,z⟩,big⟩,small⟩,(data a b s z).mp v⟩

omit [DecidableEq α] in
theorem Place.box (g : Graph M E D a) (p : Place a E D (trigger H) (budget H) us zs) :
    Box M E H us (us ++ zs) := by
  have u := sub_trans p.base g.basis.1
  have v := p.close.sub
  have d : Disj (labels us) (labels zs) := by sets
  have ub : n (labels us) ≤ border H := p.path
  have lower := Int.mul_le_mul_of_nonneg_right
    (show 1 + n (labels us) ≤ 1 + border H by omega) (small_nn H)
  change _ ≤ trigger H at lower
  obtain ⟨l,q⟩ := And.intro p.big p.small
  refine ⟨p.names,join_nd p.names p.nd d,?_,?_,?_,?_,?_⟩
  · rw [labels_append]; exact sub_left _ _
  · rw [labels_append]; sets
  · rw [labels_append,d.add]
    have := n_nonneg (labels us)
    omega
  · rw [labels_append,d.add]
    unfold limit
    omega
  · rw [labels_append]
    have w := g.skew p.base p.close
    have ok := skew_iff.mp (w.sub (sub_refl _) (show E \ (labels us ∪ labels zs) ⊆ E \ labels zs by sets))
    rw [con_con,un_of_sub (sub_left _ _)] at ok
    exact ok.symm

def window (r : List α → Int) (xs : List α) (H : Nat) : Option (List α × List α) :=
  match findPlace r xs (trigger H) (budget H) with
  | none => none
  | some (us,zs) =>
    let ys := us ++ zs
    if goodBox r xs H us ys then some (us,ys) else none

theorem window_safe (q : SoundRank M (labels xs) r) (w : window r xs H = some (us,ys)) :
    Box M (labels xs) H us ys := by
  unfold window at w
  split at w
  · contradiction
  · simp only at w
    split at w
    · next h => cases w; exact (goodBox_iff q).mp h
    · contradiction

theorem window_exists (q : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (tr : HasTree M (labels xs) H) (big : trigger H < n (labels xs)) :
    ∃ us ys, window r xs H = some (us,ys) := by
  have cap : Cap M (labels xs) (budget H) := by
    intro C s c
    simpa [budget] using circuit_bound tr s c
  obtain ⟨us,zs,e,p⟩ := place_exists q nd cap (by unfold budget; exact Nat.pow_pos (by decide))
    (trigger_nn H) big
  have ok := (goodBox_iff q).mpr (p.box (correct_graph q))
  exact ⟨us,us ++ zs,by simp [window,e,ok]⟩

end Depth.Oracle.Run
