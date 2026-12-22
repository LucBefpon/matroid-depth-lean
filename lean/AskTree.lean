/-
Compose the measured procedures. Verification counts the rank requests
along a run on every valid input. The proof includes failed thresholds.
-/
import AskRestore
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable [DecidableEq α]

def askFinish (xs : List α) (H : Nat) :=
  (localRanks xs).map fun r => finish r H xs

def resume (ds ys : List α) : Option (Answer α) → RProc α (Option (Answer α))
  | none => .done none
  | some ans => (askRestore ds ys ans).map some

def afterCut (recur : List α → RProc α (Option (Answer α))) (xs : List α) :
    Option (List α) → RProc α (Option (Answer α))
  | none => .done none
  | some ys => (recur (minus xs ys)).bind (resume (minus xs ys) ys)

def askTree (H : Nat) : Nat → List α → RProc α (Option (Answer α))
  | 0, xs => if (xs.length : Int) ≤ trigger H then askFinish xs H else .done none
  | f+1, xs =>
    if (xs.length : Int) ≤ trigger H then askFinish xs H
    else (askShrink xs H).bind (afterCut (askTree H f) xs)

def perStep (m H : Nat) := m*m + 5*m + 5 + 2*localCap H

def rankLimit (m H : Nat) := (m+1) * perStep m H

def indLimit (m H : Nat) := m * rankLimit m H

variable [Ground α] {M : Mat α} {r : List α → Int} {f m H : Nat}
variable {ans : Option (Answer α)}

theorem finish_bound (q : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (small : (xs.length : Int) ≤ trigger H) (m f : Nat) :
    Decides M (labels xs) H ((askFinish xs H).run r) ∧
    (askFinish xs H).calls r ≤ (f+1)*perStep m H := by
  rw [askFinish,run_map,calls_map]
  refine ⟨finish_ok (sampled q (sub_refl _)) nd H,?_⟩
  have h := Nat.le_trans (local_count r xs) (cap_le (Int.le_trans small (trigger_le H)))
  rw [Nat.add_mul,Nat.one_mul]
  unfold perStep
  omega

theorem resume_ok (q : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (cut : Allowed M (labels xs) ∅ H (labels ys)) (un : ys.Nodup)
    (lim : (ys.length : Int) ≤ limit H)
    (old : Decides M (labels (minus xs ys)) H ans) :
    Decides M (labels xs) H ((resume (minus xs ys) ys ans).run r) ∧
    (resume (minus xs ys) ys ans).calls r ≤ 1 + localCap H + xs.length * 4 := by
  cases ans with
  | none =>
    exact ⟨fun tr => old (tr.restrict filter_in),Nat.zero_le _⟩
  | some b =>
    rw [resume,run_map,calls_map]
    obtain ⟨p,h⟩ := old
    refine ⟨forward_correct q cut un p h,?_⟩
    have u := printed p (minus_nd _ nd)
    have v := labels_le (minus_nd ys nd) filter_in nd
    have z := cap_le lim
    have := restore_calls r (minus xs ys) ys b
    omega

theorem askTree_checked (q : SoundRank M (labels xs) r) (nd : xs.Nodup) (H : Nat)
    (size : xs.length ≤ m) (fuel : xs.length ≤ f) :
    Decides M (labels xs) H ((askTree H f xs).run r) ∧
    (askTree H f xs).calls r ≤ (f+1)*perStep m H := by
  induction f generalizing xs with
  | zero =>
    have lo := trigger_nn H
    rw [askTree,ite_eq_left (by omega)]
    exact finish_bound q nd (by omega) _ _
  | succ f ih =>
    rw [askTree]
    split
    · next s => exact finish_bound q nd s _ _
    · next large =>
      rw [run_bind,calls_bind]
      have cost : (askShrink xs H).calls r + (1 + localCap H + xs.length*4) ≤ perStep m H := by
        have h := shrink_calls q H
        have v := Nat.mul_le_mul size size
        unfold perStep
        omega
      rw [Nat.succ_mul (f+1)]
      cases w : (askShrink xs H).run r with
      | none =>
        simp only [afterCut,Proc.run,Proc.calls,Decides]
        refine ⟨?_,by omega⟩
        intro tr
        obtain ⟨ys,e⟩ := askShrink_exists q nd tr (by rw [labels_count nd]; omega)
        rw [w] at e
        contradiction
      | some ys =>
        obtain ⟨u,cut,lim⟩ := askShrink_safe q w
        have n := cut.strict
        have d := minus_nd ys nd
        rw [← labels_minus,labels_count d,labels_count nd] at n
        obtain ⟨old,uses⟩ := ih (q.after_delete (sub_refl _) ys) d (by omega) (by omega)
        obtain ⟨p,b⟩ := resume_ok q nd cut u lim old
        rw [afterCut,run_bind,calls_bind]
        exact ⟨p,by omega⟩

def thresholdPlan (xs : List α) (H : Nat) : IProc α (Option (Answer α)) :=
  translate xs (askTree H xs.length xs)

variable {ask : List α → Bool}

theorem rank_checked (q : SoundRank M (labels xs) r) (nd : xs.Nodup) (H : Nat) :
    Decides M (labels xs) H ((askTree H xs.length xs).run r) ∧
    (askTree H xs.length xs).calls r ≤ rankLimit xs.length H :=
  askTree_checked q nd H (Nat.le_refl _) (Nat.le_refl _)

theorem certified_threshold (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) (H : Nat) :
    (thresholdPlan xs H).legal (labels xs) ∧
    Decides M (labels xs) H ((thresholdPlan xs H).run ask) ∧
    (thresholdPlan xs H).calls ask ≤ indLimit xs.length H := by
  obtain ⟨u,c⟩ := rank_checked (reply_rank a) nd H
  rw [thresholdPlan,translate_run]
  exact ⟨translate_legal _ _,u,
    Nat.le_trans (translate_calls _ _ _) (Nat.mul_le_mul_left xs.length c)⟩

end Depth.Oracle.Run
