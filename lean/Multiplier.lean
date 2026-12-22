/-
Convert a script into an actual square left multiplier, together
with a two-sided inverse, by applying it to the identity.
-/
import RowChanges
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

abbrev SquareRows (K : Type) := Sheet Nat K

def unitRow (K : Type) [Field K] (i j : Nat) : K := if i = j then 1 else 0
def identity (K : Type) [Field K] (m : Nat) : SquareRows K :=
  (List.range m).map (unitRow K)

def combination : Sheet α K → (Nat → K) → (α → K)
  | [], _ => zeroRow
  | u :: G, c => plus (combination G (fun j => c (j+1))) (c 0) u

def product (D : SquareRows K) (G : Sheet α K) : Sheet α K :=
  D.map (combination G)

def Edit.matrix (p : Edit K) (m : Nat) : SquareRows K := p.run (identity K m)

theorem identity_size (K : Type) [Field K] (m : Nat) : (identity K m).length = m := by
  simp [identity]

theorem combination_zero (G : Sheet α K) : combination G zeroRow = zeroRow := by
  induction G with
  | nil => rfl
  | cons u G ih =>
    funext x
    rw [combination,plus,show (fun j : Nat => (zeroRow (K := K)) (j+1)) = zeroRow from rfl,ih]
    simp only [zeroRow]
    grind

theorem combination_plus (G : Sheet α K) (u v : Nat → K) (c : K) :
    combination G (plus u c v) = plus (combination G u) c (combination G v) := by
  induction G generalizing u v with
  | nil =>
    funext i
    simp only [combination,plus,zeroRow]
    grind
  | cons w G ih =>
    funext i
    have p := ih (fun j => u (j+1)) (fun j => v (j+1))
    change combination G (fun j => plus u c v (j+1)) = _ at p
    rw [combination,combination,combination,p]
    simp only [plus]
    grind

theorem combination_times (G : Sheet α K) (u : Nat → K) (c : K) :
    combination G (times c u) = times c (combination G u) := by
  have e : ∀ v : Nat → K, times c v = plus zeroRow c v := by
    intro v
    funext i
    simp only [times,plus,zeroRow]
    grind
  rw [e,combination_plus,combination_zero]
  funext i
  simp only [times,plus,zeroRow]
  grind

theorem product_left (G : Sheet α K) : product (identity K G.length) G = G := by
  induction G with
  | nil => rfl
  | cons u G ih =>
    have start : combination (u :: G) (unitRow K 0) = u := by
      have next : (fun j => unitRow K 0 (j+1)) = zeroRow := by
        funext j
        simp [unitRow,zeroRow]
      rw [combination,next,combination_zero]
      funext i
      simp only [plus,zeroRow,unitRow]
      grind
    have later : ∀ j, combination (u :: G) (unitRow K (j+1)) = combination G (unitRow K j) := by
      intro j
      have next : (fun k => unitRow K (j+1) (k+1)) = unitRow K j := by
        funext i
        simp [unitRow]
      rw [combination,next,show unitRow K (j+1) 0 = 0 by simp [unitRow]]
      funext i
      rw [plus]
      grind
    simp only [product,identity,List.length_cons,List.range_succ_eq_map,List.map_cons,
      List.map_map,start] at ih ⊢
    apply congrArg (List.cons u)
    refine Eq.trans ?_ ih
    exact List.map_congr_left (fun j _ => later j)

theorem Edit.natural (p : Edit K) (D : SquareRows K) (G : Sheet α K) :
    product (p.run D) G = p.run (product D G) := by
  induction p generalizing D with
  | stay => rfl
  | swap =>
    cases D with
    | nil => rfl
    | cons u D => cases D <;> rfl
  | scale c _ =>
    cases D with
    | nil => rfl
    | cons u D => simp [product,run,combination_times]
  | shear c =>
    cases D with
    | nil => rfl
    | cons u D =>
      cases D with
      | nil => rfl
      | cons v D => simp [product,run,combination_plus]
  | rest p ih =>
    cases D with
    | nil => rfl
    | cons u D =>
      change _ :: product (p.run D) G = _ :: p.run (product D G)
      rw [ih]
  | seq p q l r => rw [run,r,l,run]

theorem Edit.mul_run (p : Edit K) (G : Sheet α K) :
    product (p.matrix G.length) G = p.run G := by
  rw [matrix,natural,product_left]

theorem Edit.square (p : Edit K) (m : Nat) : (p.matrix m).length = m := by
  rw [matrix,p.length,identity_size]

theorem Edit.mul_inverse (p : Edit K) (m : Nat) :
    product (p.undo.matrix m) (p.matrix m) = identity K m ∧
    product (p.matrix m) (p.undo.matrix m) = identity K m := by
  have a := p.undo.mul_run (p.matrix m)
  have b := p.mul_run (p.undo.matrix m)
  rw [p.square] at a
  rw [p.undo.square] at b
  exact ⟨a.trans (p.reverse _),b.trans (p.forward _)⟩


theorem combination_span (G : Sheet α K) (c : Nat → K) : Span G (combination G c) := by
  induction G generalizing c with
  | nil => exact .zero
  | cons u G ih =>
    rw [combination]
    exact ((ih _).behead u).add _ (.row List.mem_cons_self)

theorem compose_row (G : Sheet α K) (B : SquareRows K) (c : Nat → K) :
    combination (product B G) c = combination G (combination B c) := by
  induction B generalizing c with
  | nil => exact (combination_zero G).symm
  | cons v B ih =>
    change combination (combination G v :: product B G) c = _
    rw [combination,combination,combination_plus,ih]

theorem product_compose (D B : SquareRows K) (G : Sheet α K) :
    product D (product B G) = product (product D B) G := by
  change List.map (combination (product B G)) D = _
  rw [show combination (product B G) = combination G ∘ combination B from
    funext (compose_row G B)]
  exact List.map_map.symm

end Depth.Oracle.Linear
