/-
Query cost of one search for a local problem, including the guard.
Only non-oracle computation follows the basis exchanges before the guard.
-/
import ExchangeCalls
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable [DecidableEq α] {H : Nat}

def proposed (xs : List α) (H : Nat) : RProc α (Option (List α × List α)) :=
  (chooseBasis xs).bind fun ds => (testGraph xs ds).map fun a =>
    (locate a ds (trigger H) (budget H) (budget H+1) 0 [] [] xs).map
      (fun p => (p.1,p.1 ++ p.2))

def checkRanks (xs : List α) (H : Nat) (us ys : List α) : RProc α Bool :=
  (request (us ++ minus xs ys)).bind fun x =>
  (request us).bind fun y =>
  (request xs).bind fun z =>
  (request ys).map fun v =>
    decide us.Nodup && decide ys.Nodup && incl us ys && incl ys xs &&
    decide ((1+(us.length : Int)) * wholeBound H < (ys.length : Int)) &&
    decide ((ys.length : Int) ≤ limit H) && (x - y == z - v)

def filterPlace (xs : List α) (H : Nat) :
    Option (List α × List α) → RProc α (Option (List α × List α))
  | none => .done none
  | some (us,ys) => (checkRanks xs H us ys).map fun b => if b then some (us,ys) else none

def askWindow (xs : List α) (H : Nat) := (proposed xs H).bind (filterPlace xs H)

theorem proposed_calls (r : List α → Int) (xs : List α) (H : Nat) :
    (proposed xs H).calls r ≤ xs.length + xs.length * xs.length := by
  rw [proposed,calls_bind,calls_map]
  exact Nat.add_le_add (choose_calls _ _) (graph_calls _ _ _)

theorem guard_run (r : List α → Int) (xs us ys : List α) (H : Nat) :
    (checkRanks xs H us ys).run r = goodBox r xs H us ys := by
  simp only [checkRanks,run_bind,run_map,run_one,goodBox]

theorem filter_calls (r : List α → Int) (xs : List α) (H : Nat) (p : Option (List α × List α)) :
    (filterPlace xs H p).calls r ≤ 4 := by
  cases p with
  | none => simp [filterPlace,Proc.calls]
  | some c =>
    obtain ⟨us,ys⟩ := c
    simp only [filterPlace,checkRanks,calls_bind,calls_map,calls_one]
    decide

theorem window_calls (r : List α → Int) (xs : List α) (H : Nat) :
    (askWindow xs H).calls r ≤ xs.length + xs.length * xs.length + 4 := by
  rw [askWindow,calls_bind]
  exact Nat.add_le_add (proposed_calls _ _ _) (filter_calls _ _ _ _)

variable [Ground α] {M : Mat α} {r : List α → Int}

theorem askWindow_safe (q : SoundRank M (labels xs) r)
    (w : (askWindow xs H).run r = some (us,ys)) : Box M (labels xs) H us ys := by
  rw [askWindow,run_bind] at w
  cases e : (proposed xs H).run r with
  | none => rw [e] at w; contradiction
  | some z =>
    obtain ⟨vs,zs⟩ := z
    rw [e,filterPlace,run_map,guard_run] at w
    split at w
    · next ok => cases w; exact (goodBox_iff q).mp ok
    · contradiction

theorem askWindow_exists (q : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (tr : HasTree M (labels xs) H) (big : trigger H < n (labels xs)) :
    ∃ us ys, (askWindow xs H).run r = some (us,ys) := by
  have cap : Cap M (labels xs) (budget H) := by
    intro C s c
    simpa [budget] using circuit_bound tr s c
  obtain ⟨n,b⟩ := q.base (sub_refl _)
  have g := graph_ok q b n
  have pos : 0 < budget H := Nat.pow_pos (by decide)
  obtain ⟨us,zs,e,p⟩ := locate_ok g cap (us := []) (ws := [])
    (f := budget H + 1) (j := 0) (by rw [labels_nil]; exact trail_zero _ _ _ _)
    nd (by simp) (trigger_nn H) big (by simp) (by omega) (by omega) pos
  have ok := (goodBox_iff q).mpr (p.box g)
  refine ⟨us,us ++ zs,?_⟩
  simp only [askWindow,proposed,run_bind,choose_run,run_map,e,Option.map_some,
    filterPlace,guard_run,ok,ite_true]

end Depth.Oracle.Run
