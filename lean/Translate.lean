/-
Translate a rank procedure to independence questions. Each question
reads a list of distinct labels from the declared input, even if an
internal computation asked for a different ordering or a repeated label.
-/
import Protocol
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {β γ : Type}

abbrev RProc (α β : Type) := Proc α Int β
abbrev IProc (α β : Type) := Proc α Bool β

variable [DecidableEq α]

/-- The check for containment also handles arbitrary inconsistent answers
to earlier requests. It never changes an honest greedy run. -/
def fill (xs : List α) : List α → IProc α (List α)
  | [] => .done []
  | i::ys => (fill xs ys).bind fun bs =>
      if i ∈ bs then .done bs
      else if (i::bs).Nodup ∧ incl (i::bs) xs = true then
        (request (i::bs)).map (fun yes => if yes then i::bs else bs)
      else .done bs

theorem fill_legal (xs ys : List α) : (fill xs ys).legal (labels xs) := by
  induction ys with
  | nil => exact True.intro
  | cons i ys ih =>
    rw [fill]
    apply legal_bind ih
    intro bs
    split
    · exact True.intro
    split
    · next h =>
      apply legal_bind
      · exact ⟨h.1,incl_iff.mp h.2,fun _ => True.intro⟩
      · exact fun _ => True.intro
    exact True.intro

variable {ask : List α → Bool}

theorem fill_calls (ask : List α → Bool) (xs ys : List α) :
    (fill xs ys).calls ask ≤ ys.length := by
  induction ys with
  | nil => exact Nat.le_refl _
  | cons i ys ih =>
    rw [fill,calls_bind,List.length_cons]
    split <;> first | simp only [Proc.calls]; omega | split <;>
      simp only [Proc.calls,calls_map,calls_one] <;> omega

def countRank (xs ys : List α) := (fill xs (meet xs ys)).map fun bs => (bs.length : Int)

def reply (xs : List α) (ask : List α → Bool) (ys : List α) := (countRank xs ys).run ask

theorem countRank_calls (ask : List α → Bool) (xs ys : List α) :
    (countRank xs ys).calls ask ≤ xs.length := by
  rw [countRank,calls_map]
  exact Nat.le_trans (fill_calls _ _ _) (List.length_filter_le _ _)

def translate (xs : List α) : RProc α β → IProc α β
  | .done v => .done v
  | .ask ys k => (countRank xs ys).bind (fun t => translate xs (k t))

theorem translate_legal (xs : List α) (p : RProc α β) :
    (translate xs p).legal (labels xs) := by
  induction p with
  | done v => exact True.intro
  | ask ys k ih =>
    rw [translate]
    exact legal_bind (legal_bind (fill_legal _ _) (fun _ => True.intro)) ih

theorem translate_run (ask : List α → Bool) (xs : List α) (p : RProc α β) :
    (translate xs p).run ask = p.run (reply xs ask) := by
  induction p with
  | done v => rfl
  | ask ys k ih => rw [translate,run_bind,ih]; rfl

theorem translate_calls (ask : List α → Bool) (xs : List α) (p : RProc α β) :
    (translate xs p).calls ask ≤ xs.length * p.calls (reply xs ask) := by
  induction p with
  | done v => simp [translate,Proc.calls]
  | ask ys k ih =>
    rw [translate,calls_bind,Proc.calls,Nat.mul_add,Nat.mul_one]
    have h := ih (reply xs ask ys)
    unfold reply at *
    have q := countRank_calls ask xs ys
    omega

variable [Ground α] {M : Mat α}

theorem fill_basis (a : SoundTest M (labels xs) ask) (s : labels ys ⊆ labels xs) :
    (fill xs ys).run ask = readBasis ask ys := by
  induction ys with
  | nil => rfl
  | cons i ys ih =>
    rw [labels_cons] at s
    have t := sub_trans (sub_left _ _) s
    obtain ⟨nd,b⟩ := a.basis t
    rw [fill,run_bind,ih t,readBasis]
    by_cases m : i ∈ readBasis ask ys
    · simp only [m,ite_true,Proc.run]
    have ok : (i::readBasis ask ys).Nodup ∧ incl (i::readBasis ask ys) xs = true := by
      refine ⟨List.nodup_cons.mpr ⟨m,nd⟩,incl_iff.mpr ?_⟩
      rw [labels_cons]
      exact un_sub (sub_trans b.1 t) (sub_trans (sub_right _ _) s)
    simp only [m,ite_false,ok,true_and,ite_true,run_map,run_one]
    rfl

theorem reply_rank (a : SoundTest M (labels xs) ask) :
    SoundRank M (labels xs) (reply xs ask) := by
  intro ys s
  have t : labels (meet xs ys) ⊆ labels xs := filter_in
  have e : labels (meet xs ys) = labels ys := by rw [labels_meet]; sets
  rw [reply,countRank,run_map,fill_basis a t]
  exact (a.rank _ t).trans (congrArg M.r e)

end Depth.Oracle.Run
