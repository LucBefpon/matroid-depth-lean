/-
Executable exact decision and construction with reductions. Fuel counts
strict deletions. An optimal witness is returned on every yes-instance.
Failure is possible precisely above the threshold.
-/
import BuildBack
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable [DecidableEq α]

def finish (r : List α → Int) (H : Nat) (xs : List α) : Option (Answer α) :=
  let ans := dynamicRank r xs
  if ans.height ≤ H then some ans else none

def runAt (r : List α → Int) (H : Nat) : Nat → List α → Option (Answer α)
  | 0, xs => if (xs.length : Int) ≤ trigger H then finish r H xs else none
  | f+1, xs =>
    if (xs.length : Int) ≤ trigger H then finish r H xs
    else
      match shrink r xs H with
      | none => none
      | some ys =>
        let old := minus xs ys
        (runAt r H f old).map (bring r old ys)

def threshold (ask : List α → Bool) (xs : List α) (H : Nat) :=
  runAt (readRank ask) H xs.length xs

def through (ask : List α → Bool) (xs : List α) (maxHeight : Nat) :=
  firstAnswer (List.range (maxHeight+1)) (threshold ask xs)

def optimum (ask : List α → Bool) (xs : List α) : Answer α :=
  (through ask xs xs.length).getD ⟨0,[]⟩

variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}

variable {f : Nat} {ans : Answer α}

def Decides (M : Mat α) (E : S α) (H : Nat) : Option (Answer α) → Prop
  | none => ¬ HasTree M E H
  | some a => Right M E a ∧ a.height ≤ (H : Int)

theorem finish_ok (q : SoundRank M (labels xs) r) (nd : xs.Nodup) (H : Nat) :
    Decides M (labels xs) H (finish r H xs) := by
  have opt := dynamic_rank_exact q nd
  simp only [finish]
  split
  · next l => exact ⟨opt,l⟩
  · next h => exact fun tr => h (opt.2.2 _ tr)

theorem run_correct (q : SoundRank M (labels xs) r) (nd : xs.Nodup) (H : Nat)
    (fuel : xs.length ≤ f) : Decides M (labels xs) H (runAt r H f xs) := by
  induction f generalizing xs with
  | zero =>
    have lo := trigger_nn H
    rw [runAt,ite_eq_left (by omega)]
    exact finish_ok q nd H
  | succ f ih =>
    rw [runAt]
    split
    · exact finish_ok q nd H
    · next h =>
      cases e : shrink r xs H with
      | none =>
        simp only
        intro tr
        obtain ⟨ys,w⟩ := shrink_exists q nd tr (by rw [labels_count nd]; omega)
        rw [e] at w
        contradiction
      | some ys =>
        obtain ⟨un,a,_⟩ := shrink_safe q e
        have n := a.strict
        have d := minus_nd ys nd
        rw [← labels_minus,labels_count d,labels_count nd] at n
        have old := ih (q.after_delete (sub_refl _) ys) d (by omega)
        simp only
        cases w : runAt r H f (minus xs ys) with
        | none =>
          rw [w] at old
          exact fun tr => old (tr.restrict filter_in)
        | some l =>
          rw [w] at old
          obtain ⟨ok,lo⟩ := old
          exact ⟨bring_correct q a un ok lo,lo⟩

theorem threshold_correct (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) (H : Nat) :
    Decides M (labels xs) H (threshold ask xs H) := run_correct a.rank nd H (Nat.le_refl _)

theorem threshold_no (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    threshold ask xs H = none ↔ ¬HasTree M (labels xs) H := by
  have q := threshold_correct a nd H
  cases e : threshold ask xs H with
  | none =>
    rw [e] at q
    exact iff_of_true rfl q
  | some x =>
    rw [e] at q
    obtain ⟨v,l⟩ := q
    exact iff_of_false (by simp) (fun h => h (v.2.1.mono l))

theorem threshold_yes (a : SoundTest M (labels xs) ask) (nd : xs.Nodup)
    (ok : threshold ask xs H = some ans) :
    Realizes M (labels xs) ans ∧ Exact M (labels xs) ans.height ∧ ans.height ≤ H := by
  have q := threshold_correct a nd H
  rw [ok] at q
  exact ⟨q.1.1,q.1.2,q.2⟩

theorem through_exists (a : SoundTest M (labels xs) ask) (nd : xs.Nodup)
    (tr : HasTree M (labels xs) H) :
    ∃ ans, through ask xs H = some ans := by
  cases e : threshold ask xs H with
  | none => exact False.elim ((threshold_no a nd).mp e tr)
  | some x => exact first_exists (List.mem_range.mpr (Nat.lt_succ_self H)) e

theorem through_exact (a : SoundTest M (labels xs) ask) (nd : xs.Nodup)
    (w : through ask xs H = some ans) : Right M (labels xs) ans ∧ ans.height ≤ H := by
  obtain ⟨j,m,e⟩ := first_yes w
  have h := List.mem_range.mp m
  obtain ⟨s,t,l⟩ := threshold_yes a nd e
  exact ⟨⟨s,t⟩,by omega⟩

theorem optimum_correct (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    Realizes M (labels xs) (optimum ask xs) ∧
      Exact M (labels xs) (optimum ask xs).height := by
  have bound := M.card (labels xs)
  rw [labels_count nd] at bound
  obtain ⟨z,w⟩ := through_exists a nd ((HasTree.rank _ _).mono bound)
  rw [optimum,w]
  exact (through_exact a nd w).1

end Depth.Oracle.Run
