/-
Stop at the first successful threshold. The adaptive plan constructs an
optimal tree. Its bound uses the true optimum without knowing it in advance.
-/
import AskTree
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {i j : Nat}

theorem small_mono (h : i ≤ j) : wholeBound i ≤ wholeBound j := by
  have form (d : Nat) : wholeBound d =
      (((2*d+3)*(8*(2*d+3))^d : Nat) : Int) := by
    rw [wholeBound_eq]
    simp
  rw [form,form,Int.ofNat_le]
  exact Nat.mul_le_mul (by omega)
    (Nat.le_trans (Nat.pow_le_pow_left (by omega) i) (Nat.pow_le_pow_right (by omega) h))

theorem limit_mono (h : i ≤ j) : limit i ≤ limit j := by
  have k : budget i ≤ budget j := Nat.pow_le_pow_right (by decide) h
  have q : border i ≤ border j :=
    Int.mul_le_mul (Int.ofNat_le.mpr k) (Int.ofNat_le.mpr k) (by omega) (by omega)
  have b : trigger i ≤ trigger j := Int.mul_le_mul (by omega) (small_mono h) (small_nn _)
    (by have := border_nn j; omega)
  unfold limit
  omega

theorem ind_mono (m : Nat) (h : i ≤ j) : indLimit m i ≤ indLimit m j := by
  have q : localCap i ≤ localCap j :=
    Nat.pow_le_pow_right (by decide) (Int.toNat_le_toNat (limit_mono h))
  unfold indLimit rankLimit
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  unfold perStep
  omega

variable [DecidableEq α]

def sweep (xs : List α) : Nat → Nat → IProc α (Option (Answer α))
  | 0, j => thresholdPlan xs j
  | f+1, j => (thresholdPlan xs j).bind fun out =>
    match out with
    | some a => .done (some a)
    | none => sweep xs f (j+1)

def plan (xs : List α) : IProc α (Answer α) :=
  (sweep xs xs.length 0).map (fun ans => ans.getD ⟨0,[]⟩)

theorem sweep_legal (xs : List α) (f j : Nat) : (sweep xs f j).legal (labels xs) := by
  induction f generalizing j with
  | zero => exact translate_legal _ _
  | succ f ih =>
    rw [sweep]
    apply legal_bind (translate_legal _ _)
    intro v
    cases v with
    | none => exact ih _
    | some a => exact True.intro

theorem plan_legal (xs : List α) : (plan xs).legal (labels xs) :=
  legal_bind (sweep_legal _ _ _) (fun _ => True.intro)

variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}


theorem sweep_checked (a : SoundTest M (labels xs) ask) (nd : xs.Nodup)
    (tr : HasTree M (labels xs) H) (start : j ≤ H) (f : Nat) (room : H ≤ j + f) :
    (∃ ans, (sweep xs f j).run ask = some ans ∧ Right M (labels xs) ans) ∧
    (sweep xs f j).calls ask ≤ (H-j+1)*indLimit xs.length H := by
  induction f generalizing j with
  | zero =>
    have e : j = H := by omega
    subst j
    obtain ⟨_,p,c⟩ := certified_threshold a nd H
    rw [sweep,Nat.sub_self,Nat.zero_add,Nat.one_mul]
    refine ⟨?_,c⟩
    cases w : (thresholdPlan xs H).run ask with
    | none => rw [w] at p; exact False.elim (p tr)
    | some x => rw [w] at p; exact ⟨x,rfl,p.1⟩
  | succ f ih =>
    obtain ⟨_,p,q⟩ := certified_threshold a nd j
    have c := Nat.le_trans q (ind_mono xs.length start)
    rw [sweep,run_bind,calls_bind]
    cases w : (thresholdPlan xs j).run ask with
    | some x =>
      rw [w] at p
      simp only [Proc.run,Proc.calls,Nat.add_zero]
      exact ⟨⟨x,rfl,p.1⟩,Nat.le_trans c (by rw [Nat.add_mul,Nat.one_mul]; omega)⟩
    | none =>
      rw [w] at p
      have lt : j < H := Nat.lt_of_le_of_ne start (fun e => p (by rwa [e]))
      obtain ⟨s,u⟩ := ih (j := j+1) (by omega) (by omega)
      refine ⟨s,?_⟩
      rw [show H-j+1 = (H-(j+1)+1)+1 by omega,Nat.succ_mul]
      simp only
      omega

theorem checked_plan (a : SoundTest M (labels xs) ask) (nd : xs.Nodup)
    (tr : HasTree M (labels xs) H) (room : H ≤ xs.length) :
    let out := (plan xs).run ask
    Realizes M (labels xs) out ∧ Exact M (labels xs) out.height ∧
      (plan xs).calls ask ≤ (H+1)*indLimit xs.length H := by
  obtain ⟨⟨ans,e,p⟩,c⟩ := sweep_checked a nd tr (Nat.zero_le _) xs.length (by omega)
  simp only [plan,run_map,calls_map,e,Option.getD_some,Nat.sub_zero] at *
  exact ⟨p.1,p.2,c⟩

theorem certified_optimum (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    let out := (plan xs).run ask
    let d := out.height.toNat
    (plan xs).legal (labels xs) ∧ Realizes M (labels xs) out ∧
      Exact M (labels xs) out.height ∧
      (plan xs).calls ask ≤ (d+1)*indLimit xs.length d := by
  have u := M.card (labels xs)
  rw [labels_count nd] at u
  have tr := (HasTree.rank M (labels xs)).mono u
  obtain ⟨p,o,_⟩ := checked_plan a nd tr (Nat.le_refl _)
  have bound := o.2 _ tr
  have h := o.1.mono (show ((plan xs).run ask).height ≤
    ((((plan xs).run ask).height.toNat) : Int) by omega)
  have c := (checked_plan a nd h (by omega)).2.2
  exact ⟨plan_legal _,p,o,c⟩

end Depth.Oracle.Run
