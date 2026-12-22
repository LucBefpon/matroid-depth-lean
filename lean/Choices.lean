/-
Enumerate subsets locally. A table of one independence bit per subset
suffices for both the exact solver and all local searches on the same
restriction.
-/
import Serialize
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {β : Type} {v : β} {ls : List β} {p : β → Bool}

def pick (l : List β) (p : β → Bool) : Option β := l.find? p

theorem pick_some (h : pick ls p = some v) : v ∈ ls ∧ p v = true := by
  induction ls with
  | nil => simp [pick] at h
  | cons w ws ih =>
    unfold pick at h
    rw [List.find?_cons] at h
    split at h
    · next z => cases h; exact ⟨List.mem_cons_self,z⟩
    · have u := ih h
      exact ⟨List.mem_cons_of_mem _ u.1,u.2⟩

theorem pick_exists (m : v ∈ ls) (a : p v = true) : ∃ w, pick ls p = some w := by
  cases h : pick ls p with
  | none =>
    unfold pick at h
    have := List.find?_eq_none.mp h v m
    simp [a] at this
  | some w => exact ⟨w,rfl⟩

def subsets (xs : List α) : List (List α) := (cuts xs).map Prod.fst

theorem subsets_len (xs : List α) : (subsets xs).length = 2^xs.length := by
  rw [subsets,List.length_map,count_cuts]

theorem listed (nd : xs.Nodup) (m : ys ∈ subsets xs) :
    ys.Nodup ∧ labels ys ⊆ labels xs := by
  obtain ⟨⟨ys,zs⟩,p,rfl⟩ := List.mem_map.mp m
  obtain ⟨n,_,_,e⟩ := cuts_valid p nd
  exact ⟨n,by change labels ys ⊆ labels xs; sets⟩

theorem subsets_all (h : A ⊆ labels xs) : ∃ ys, ys ∈ subsets xs ∧ labels ys = A := by
  obtain ⟨ys,zs,p,e,_⟩ := cuts_all (sd_disj _ _).sym (split_un' h)
  exact ⟨ys,List.mem_map.mpr ⟨(ys,zs),p,rfl⟩,e⟩

def bits (ask : List α → Bool) (xs : List α) : List (List α × Bool) :=
  (subsets xs).map fun ys => (ys,ask ys)

theorem bits_count (ask : List α → Bool) (xs : List α) :
    (bits ask xs).length = 2^xs.length := by
  rw [bits,List.length_map,subsets_len]

variable [DecidableEq α] [Ground α] {M : Mat α} {ask : List α → Bool} {r : List α → Int}

def tableTest (db : List (List α × Bool)) (xs : List α) : Bool :=
  db.any fun z => same xs z.1 && z.2

def tableRank (ask : List α → Bool) (xs : List α) :=
  readRank (tableTest (bits ask xs))

theorem bits_exact (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    SoundTest M (labels xs) (tableTest (bits ask xs)) := by
  intro ys _ s
  simp only [tableTest,bits,List.any_eq_true,List.mem_map,Bool.and_eq_true,same_iff]
  constructor
  · rintro ⟨u,⟨zs,m,rfl⟩,e,h⟩
    obtain ⟨n,ss⟩ := listed nd m
    rw [e]
    exact (a zs n ss).mp h
  · intro h
    obtain ⟨zs,m,e⟩ := subsets_all s
    obtain ⟨n,ss⟩ := listed nd m
    refine ⟨(zs,ask zs),⟨zs,m,rfl⟩,e.symm,?_⟩
    exact (a zs n ss).mpr (by rwa [e])

theorem table_rank (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    SoundRank M (labels xs) (tableRank ask xs) :=
  (bits_exact a nd).rank

def bitSolver (ask : List α → Bool) (xs : List α) :=
  dynamicRank (tableRank ask xs) xs

theorem bit_exact (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    Right M (labels xs) (bitSolver ask xs) :=
  dynamic_rank_exact (table_rank a nd) nd

end Depth.Oracle.Run
