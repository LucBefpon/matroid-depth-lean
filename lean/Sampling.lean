/-
One explicit list of rank questions supplies a local value table. For
contractions a common prefix and its rank are subtracted from all rows.
-/
import Translate
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable [DecidableEq α] {db : Caps α} {tests : List (List α)} {r : List α → Int}

def cached (data : Caps α) (zs : List α) : Int :=
  match pick data (fun p => same zs p.1) with
  | none => 0
  | some p => p.2

def collectRows (ds : List α) (k : Int) (tests : List (List α)) : RProc α (List α → Int) :=
  (queryList (fun ys => (request (ds ++ ys)).map (fun v => (ys,v-k))) tests).map cached

def localRanks (xs : List α) := collectRows [] 0 (subsets xs)

def privateRanks (ds xs : List α) : RProc α (List α → Int) :=
  (request ds).bind fun k => collectRows ds k (subsets xs)

theorem collect_count (r : List α → Int) (ds : List α) (k : Int) (tests : List (List α)) :
    (collectRows ds k tests).calls r ≤ tests.length := by
  rw [collectRows,calls_map]
  simpa only [Nat.mul_one] using calls_list r
    (fun ys => (request (ds ++ ys)).map (fun v => (ys,v-k))) tests 1 (by simp)

theorem local_count (r : List α → Int) (xs : List α) :
    (localRanks xs).calls r ≤ 2^xs.length :=
  (subsets_len xs) ▸ collect_count r [] 0 (subsets xs)

theorem private_count (r : List α → Int) (ds xs : List α) :
    (privateRanks ds xs).calls r ≤ 1+2^xs.length := by
  rw [privateRanks,calls_bind,calls_one,run_one,← subsets_len]
  exact Nat.add_le_add_left (collect_count _ _ _ _) _

variable [Ground α] {M : Mat α} {k : Int} {ds : List α}

theorem cached_exact (q : SoundRank M E r) (s : labels ds ∪ labels xs ⊆ E)
    (m : ∃ ys, ys ∈ tests ∧ labels ys = labels xs) :
    ((collectRows ds k tests).run r) xs = M (labels ds ∪ labels xs) - k := by
  obtain ⟨ys,mem,eq⟩ := m
  let cells := tests.map fun ys => (ys,r (ds ++ ys)-k)
  have keep : (ys,r (ds ++ ys)-k) ∈ cells := List.mem_map.mpr ⟨ys,mem,rfl⟩
  obtain ⟨p,e⟩ := pick_exists (p := fun p => same xs p.1) keep (same_iff.mpr eq.symm)
  obtain ⟨inCells,z⟩ := pick_some e
  have id := same_iff.mp z
  simp only [collectRows,run_map,run_list,run_one]
  change cached cells xs = _
  rw [cached,e]
  obtain ⟨us,h,u⟩ := List.mem_map.mp inCells
  subst p
  change labels xs = labels us at id
  have be : labels (ds ++ us) = labels ds ∪ labels xs := by rw [labels_append,id]
  change r (ds ++ us) - k = _
  rw [q _ (by rwa [be]),be]

theorem sampled (q : SoundRank M E r) (s : labels xs ⊆ E) :
    SoundRank M (labels xs) ((localRanks xs).run r) := by
  intro ys m
  have p := cached_exact (k := 0) (ds := []) q
    (by rw [labels_nil,empty_un]; exact sub_trans m s) (subsets_all m)
  simpa [localRanks] using p

theorem sampled_private (q : SoundRank M E r) (s : labels ds ∪ labels xs ⊆ E) :
    SoundRank (M ／ labels ds) (labels xs) ((privateRanks ds xs).run r) := by
  intro ys m
  rw [privateRanks,run_bind,run_one,cached_exact q (by sets) (subsets_all m),con_r,
      q ds (sub_trans (sub_left _ _) s)]

end Depth.Oracle.Run
