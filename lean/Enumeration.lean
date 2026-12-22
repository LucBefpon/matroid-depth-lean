/-
A duplicate-free covering list gives the cardinality structure used in the
rank calculus. Conversely the cardinality axioms force such a list to exist.
No decision procedure on the predicates being counted is required.
-/
import Base
set_option autoImplicit false
namespace Depth
variable {α : Type}
namespace Enumeration
open Classical

noncomputable def count (X : S α) : List α → Int
  | [] => 0
  | i :: xs => (if i ∈ X then 1 else 0) + count X xs

theorem empty (xs : List α) : count ∅ xs = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [count, ih]

theorem absent {xs : List α} {i : α} (no : i ∉ xs) : count {i} xs = 0 := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have ne : i ≠ j := fun e => no (List.mem_cons.mpr (Or.inl e))
    have ni : i ∉ xs := fun h => no (List.mem_cons.mpr (Or.inr h))
    simp [count, Ne.symm ne, ih ni]

theorem singleton {xs : List α} {i : α} (nd : xs.Nodup) (hi : i ∈ xs) : count {i} xs = 1 := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp hi with eq | mem
    · subst j
      simp [count, absent fresh]
    · have ne : j ≠ i := fun e => fresh (e.symm ▸ mem)
      simp [count, ne, ih tail mem]

theorem mono {X Y : S α} (s : X ⊆ Y) (xs : List α) : count X xs ≤ count Y xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    by_cases hx : i ∈ X
    · simp [count, hx, s hx, ih]
    · by_cases hy : i ∈ Y <;> simp [count, hx, hy] <;> omega

theorem add (X Y : S α) (xs : List α) :
    count (X ∪ Y) xs + count (X ∩ Y) xs = count X xs + count Y xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases hx : i ∈ X <;> by_cases hy : i ∈ Y <;> simp [count, hx, hy] <;> omega

theorem total (xs : List α) : count AllSet xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [count, ih]; omega

end Enumeration

/-- Construct the ground structure from an enumeration without repeats. -/
@[instance_reducible] noncomputable def Ground.ofList (xs : List α) (nd : xs.Nodup) (all : ∀ i, i ∈ xs) :
    Ground α where
  n X := Enumeration.count X xs
  zero := Enumeration.empty xs
  one i := Enumeration.singleton nd (all i)
  mono s := Enumeration.mono s xs
  add X Y := Enumeration.add X Y xs

theorem Ground.ofList_total (xs : List α) (nd : xs.Nodup) (all : ∀ i, i ∈ xs) :
    (Ground.ofList xs nd all).n AllSet = xs.length := Enumeration.total xs

/-- Every scope, including the whole type, can be enumerated without
repetition under the ground axioms. -/
theorem Ground.enumerate [Ground α] (X : S α) :
    ∃ xs : List α, xs.Nodup ∧ ∀ i, i ∈ xs ↔ i ∈ X := by
  by_cases e : X = ∅
  · subst X; exact ⟨[], by simp, by simp⟩
  obtain ⟨i, hi⟩ := nonempty.mp e
  obtain ⟨xs, nd, all⟩ := Ground.enumerate (X \ {i})
  have fresh : i ∉ xs := fun h => ((all i).mp h).2 rfl
  refine ⟨i :: xs, List.nodup_cons.mpr ⟨fresh, nd⟩, ?_⟩
  intro j
  rw [List.mem_cons, all]
  sets
termination_by (n X).toNat
decreasing_by have := n_pos e; have := n_erase hi; omega

theorem Ground.iff_list (α : Type) :
    Nonempty (Ground α) ↔ ∃ xs : List α, xs.Nodup ∧ ∀ i, i ∈ xs := by
  constructor
  · rintro ⟨g⟩
    letI := g
    obtain ⟨xs, nd, all⟩ := Ground.enumerate (AllSet : S α)
    exact ⟨xs, nd, fun i => (all i).mpr mem_all⟩
  · rintro ⟨xs, nd, all⟩
    exact ⟨Ground.ofList xs nd all⟩

/-- Cardinality is independent of the enumeration, even if one of the
two ground structures is given only by the cardinality axioms. -/
theorem Ground.agree (g h : Ground α) (X : S α) : g.n X = h.n X := by
  by_cases e : X = ∅
  · subst X; exact g.zero.trans h.zero.symm
  obtain ⟨i, hi⟩ := nonempty.mp e
  have eq := Ground.agree g h (X \ {i})
  have := @n_erase α i X g hi
  have := @n_erase α i X h hi
  omega
termination_by (g.n X).toNat
decreasing_by have := @n_pos α X g e; have := @n_erase α i X g hi; omega

theorem Ground.count_eq [g : Ground α] (xs : List α) (nd : xs.Nodup) (all : ∀ i, i ∈ xs)
    (X : S α) : Enumeration.count X xs = n X :=
  (Ground.ofList xs nd all).agree g X

end Depth
