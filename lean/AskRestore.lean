/-
Reconstruct every row by rank queries on four exterior sets and use a
single private table for the omitted block. The printed scopes are the
ones certified by the attachment theorem.
-/
import AskOmit
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable [DecidableEq α]

def askRow (ds cs row : List α) : RProc α (List α) :=
  (request ds).bind fun x =>
  (request (ds ++ cs)).bind fun y =>
  (request (minus ds row)).bind fun u =>
  (request (minus ds row ++ cs)).map fun v =>
    if y - x < v - u then row ++ cs else row

def askRestore (ds cs : List α) (ans : Answer α) : RProc α (Answer α) :=
  (privateRanks ds cs).bind fun privateTable =>
  (queryList (askRow ds cs) ans.rows).map fun old =>
    ⟨ans.height,old ++ (dynamicRank privateTable cs).rows⟩

theorem row_run (r : List α → Int) (ds cs row : List α) :
    (askRow ds cs row).run r = extendRow r ds cs row := by
  simp [askRow,extendRow,reduced]
  rfl

theorem row_calls (r : List α → Int) (ds cs row : List α) :
    (askRow ds cs row).calls r = 4 := by
  simp [askRow]

theorem restore_run (r : List α → Int) (ds cs : List α) (ans : Answer α) :
    (askRestore ds cs ans).run r =
    rebuilt r ds cs ans (dynamicRank ((privateRanks ds cs).run r) cs) := by
  simp only [askRestore,run_bind,run_map,run_list,row_run,rebuilt]

theorem restore_calls (r : List α → Int) (ds cs : List α) (ans : Answer α) :
    (askRestore ds cs ans).calls r ≤ 1 + 2^cs.length + ans.rows.length * 4 := by
  rw [askRestore,calls_bind,calls_map]
  exact Nat.add_le_add (private_count _ _ _) (calls_list _ _ _ _ (by simp [row_calls]))

variable [Ground α] {M : Mat α} {r : List α → Int} {H : Nat} {ans : Answer α}

theorem forward_correct (q : SoundRank M (labels xs) r)
    (a : Allowed M (labels xs) A H (labels ys)) (nd : ys.Nodup)
    (old : Right M (labels (minus xs ys)) ans) (lo : ans.height ≤ H) :
    Right M (labels xs) ((askRestore (minus xs ys) ys ans).run r) ∧
      ((askRestore (minus xs ys) ys ans).run r).height ≤ H := by
  have dis : Disj (labels (minus xs ys)) (labels ys) := by rw [labels_minus]; exact sd_disj _ _
  have eq : labels (minus xs ys) ∪ labels ys = labels xs := by rw [labels_minus,split_un a.sub]
  have pr := dynamic_rank_exact (sampled_private q
    (show labels (minus xs ys) ∪ labels ys ⊆ labels xs by rw [eq]; exact sub_refl _)) nd
  have ok := rebuilt_correct (show SoundRank M (labels (minus xs ys) ∪ labels ys) r by rwa [eq])
    (show Allowed M (labels (minus xs ys) ∪ labels ys) A H (labels ys) by rwa [eq]) dis old lo pr
  rw [restore_run]
  exact ⟨by rwa [eq] at ok,lo⟩

omit [DecidableEq α] in
theorem printed (u : Right M (labels xs) ans) (nd : xs.Nodup) : ans.rows.length ≤ xs.length := by
  have size := u.1.length
  have lim := M.card (labels xs)
  rw [labels_count nd] at lim
  omega

end Depth.Oracle.Run
