/-
Elementary row changes. A script works at any number of columns,
so it can also be applied to an identity matrix to get a multiplier.
-/
import ColumnRank
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

inductive Edit (K : Type) [Field K] where
  | stay
  | swap
  | scale (c : K) (nonzero : c ≠ 0)
  | shear (c : K)
  | rest (p : Edit K)
  | seq (p q : Edit K)

def Edit.run : Edit K → Sheet α K → Sheet α K
  | .stay, G => G
  | .swap, u :: v :: G => v :: u :: G
  | .swap, G => G
  | .scale c _, u :: G => times c u :: G
  | .scale _ _, [] => []
  | .shear c, u :: v :: G => u :: plus v c u :: G
  | .shear _, G => G
  | .rest p, u :: G => u :: p.run G
  | .rest _, [] => []
  | .seq p q, G => q.run (p.run G)

theorem nz_inv {c : K} (h : c ≠ 0) : c⁻¹ ≠ 0 := by
  have := Field.inv_mul_cancel h
  have := Field.zero_ne_one (α := K)
  grind

def Edit.undo : Edit K → Edit K
  | .stay => .stay
  | .swap => .swap
  | .scale c a => .scale c⁻¹ (nz_inv a)
  | .shear c => .shear (-c)
  | .rest p => .rest p.undo
  | .seq p q => .seq q.undo p.undo

theorem Edit.length (p : Edit K) (G : Sheet α K) : (p.run G).length = G.length := by
  induction p generalizing G with
  | stay => rfl
  | scale c h => cases G <;> rfl
  | rest p ih => cases G <;> simp [run,ih]
  | seq p q l r => rw [run,r,l]
  | swap | shear =>
    cases G with
    | nil => rfl
    | cons u G => cases G <;> rfl

theorem Edit.reverse (p : Edit K) (G : Sheet α K) : p.undo.run (p.run G) = G := by
  induction p generalizing G with
  | stay => rfl
  | swap =>
    cases G with
    | nil => rfl
    | cons u G => cases G <;> rfl
  | scale c h =>
    cases G with
    | nil => rfl
    | cons u G =>
      rw [undo,run,run]
      have eq : times c⁻¹ (times c u) = u := by
        funext x
        rw [times,times,← Semiring.mul_assoc,Field.inv_mul_cancel h,Semiring.one_mul]
      rw [eq]
  | shear c =>
    cases G with
    | nil => rfl
    | cons u G =>
      cases G with
      | nil => rfl
      | cons v G =>
        rw [undo,run,run]
        have e : plus (plus v c u) (-c) u = v := by
          funext x
          rw [plus,plus]
          grind
        rw [e]
  | rest p ih => cases G <;> simp [undo,run,ih]
  | seq p q l r => rw [undo,run,run,r,l]

theorem Edit.involutive (p : Edit K) : p.undo.undo = p := by
  induction p with
  | stay | swap => rfl
  | scale c h =>
    have eq : c⁻¹⁻¹ = c := by
      have := Field.inv_mul_cancel (nz_inv h)
      have := Field.mul_inv_cancel h
      grind
    simp [undo,eq]
  | shear c =>
    have eq : - -c = c := by grind
    simp [undo,eq]
  | rest p ih => simp [undo,ih]
  | seq p q l r => simp [undo,l,r]

theorem Edit.forward (p : Edit K) (G : Sheet α K) : p.run (p.undo.run G) = G := by
  have a := p.undo.reverse G
  rwa [p.involutive] at a

theorem Edit.includeRows (p : Edit K) (G : Sheet α K) : ∀ u, u ∈ p.run G → Span G u := by
  induction p generalizing G with
  | stay => exact fun _ m => Span.row m
  | swap =>
    cases G with
    | nil => exact fun _ m => Span.row m
    | cons u G =>
      cases G with
      | nil => exact fun _ m => Span.row m
      | cons v G =>
        intro w m
        simp only [run,List.mem_cons] at m
        exact Span.row (by simp only [List.mem_cons]; grind)
  | scale c h =>
    cases G with
    | nil => exact fun _ m => Span.row m
    | cons u G =>
      intro v m
      rw [run] at m
      rcases List.mem_cons.mp m with rfl|a
      · exact (Span.row List.mem_cons_self).smul _
      exact Span.row (List.mem_cons_of_mem u a)
  | shear c =>
    cases G with
    | nil => exact fun _ m => Span.row m
    | cons u G =>
      cases G with
      | nil => exact fun _ m => Span.row m
      | cons v G =>
        intro w m
        simp only [run,List.mem_cons] at m
        rcases m with rfl|rfl|a
        · exact Span.row List.mem_cons_self
        · exact (Span.row (List.mem_cons_of_mem u List.mem_cons_self)).add c
            (Span.row List.mem_cons_self)
        exact Span.row (by simp [a])
  | rest p ih =>
    cases G with
    | nil => exact fun _ m => Span.row m
    | cons u G =>
      intro v m
      rw [run] at m
      rcases List.mem_cons.mp m with rfl|a
      · exact Span.row List.mem_cons_self
      exact (ih G v a).behead u
  | seq p q l r => exact fun v m => (r _ v m).transport (l G)

theorem Edit.same (p : Edit K) (G : Sheet α K) (u : α → K) :
    Span (p.run G) u ↔ Span G u := by
  refine ⟨fun a => a.transport (p.includeRows G),fun a => ?_⟩
  exact a.transport fun v m => p.undo.includeRows (p.run G) v (by rwa [p.reverse])

theorem Edit.cut (p : Edit K) (G : Sheet α K) : Cuts G ∅ (p.run G) := by
  intro v
  rw [p.same]
  exact Cuts.initial _ _

theorem Edit.preserves [Ground α] (p : Edit K) (G : Sheet α K) (A : S α) :
    columns (p.run G) A = columns G A := by
  rw [(p.cut G).rank,empty_un,(columns G).zero,Int.sub_zero]

end Depth.Oracle.Linear
