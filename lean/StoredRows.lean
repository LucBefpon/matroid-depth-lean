/-
Tabulate the active coordinates after each row change. The fallback
for other coordinates preserves the full function, so every implementation
below agrees with its specification even on a proper label subset.
-/
import OptimalMatrix
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

variable [DecidableEq α]

structure CacheRow (α K : Type) where
  table : List (α × K)
  fallback : α → K

def tabulate (xs : List α) (v : α → K) : CacheRow α K :=
  ⟨xs.map (fun x => (x,v x)),v⟩

def CacheRow.atCol (a : CacheRow α K) (i : α) : K :=
  match a.table.lookup i with
  | some z => z
  | none => a.fallback i

omit [Field K] in
theorem atCol_tabulate (xs : List α) (v : α → K) : (tabulate xs v).atCol = v := by
  funext y
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold CacheRow.atCol tabulate at *
    by_cases e : y = x
    · subst y; simp
    simp only [List.map_cons,List.lookup_cons,beq_eq_false_iff_ne.mpr e]
    exact ih

def Edit.tabular (xs : List α) :
    Edit K → List (CacheRow α K) → List (CacheRow α K)
  | .stay, G => G
  | .swap, u :: v :: G => v :: u :: G
  | .swap, G => G
  | .scale c _, u :: G => tabulate xs (times c u.atCol) :: G
  | .scale _ _, [] => []
  | .shear c, u :: v :: G => u :: tabulate xs (plus v.atCol c u.atCol) :: G
  | .shear _, G => G
  | .rest p, u :: G => u :: p.tabular xs G
  | .rest _, [] => []
  | .seq p q, G => q.tabular xs (p.tabular xs G)

theorem Edit.tabular_eq (p : Edit K) (xs : List α) (G : List (CacheRow α K)) :
    (p.tabular xs G).map CacheRow.atCol = p.run (G.map CacheRow.atCol) := by
  induction p generalizing G with
  | stay => rfl
  | seq p q l r => rw [tabular,r,l,run]
  | scale => cases G <;> simp [run,tabular,atCol_tabulate]
  | rest p ih => cases G <;> simp [run,tabular,ih]
  | shear | swap =>
    cases G with
    | nil => rfl
    | cons v G =>
      cases G with
      | nil => rfl
      | cons w G => simp only [List.map_cons,tabular,run,atCol_tabulate]

def Edit.array (xs : List α) (p : Edit K) (G : Sheet α K) :=
  (p.tabular xs (G.map (tabulate xs))).map CacheRow.atCol

theorem Edit.array_eq (p : Edit K) (xs : List α) (G : Sheet α K) :
    p.array xs G = p.run G := by
  rw [array,tabular_eq,List.map_map]
  have a : CacheRow.atCol ∘ (tabulate (K := K) xs) = id := funext (atCol_tabulate xs)
  rw [a,List.map_id]

def clearArray (xs : List α) (x : α) (G : Sheet α K) (p : Edit K) : Edit K :=
  .seq p (sweep x (p.array xs G).tail)

theorem clearArray_eq (xs : List α) (x : α) (G : Sheet α K) (p : Edit K) :
    clearArray xs x G p = clearPivot x G p := by
  rw [clearArray,p.array_eq,clearPivot]

variable [DecidableEq K]

def eliminateArray (us : List α) (G : Sheet α K) : List α → Reduction K
  | [] => nonePort K
  | x :: xs =>
    match pick x 0 G with
    | none => eliminateArray us G xs
    | some p =>
      let q := clearArray us x G p
      restore q (eliminateArray us (q.array us G).tail xs)

theorem eliminateArray_eq (us : List α) (G : Sheet α K) (xs : List α) :
    eliminateArray us G xs = eliminate G xs := by
  induction xs generalizing G with
  | nil => rfl
  | cons x xs ih =>
    rw [eliminateArray,eliminate]
    cases pick x 0 G <;> simp only [ih,clearArray_eq,Edit.array_eq]

def askMatrix (G : Sheet α K) (xs : List α) : Bool :=
  (eliminateArray xs G xs).count == xs.length

theorem ask_eq (G : Sheet α K) : askMatrix G = test G := by
  funext xs
  rw [askMatrix,eliminateArray_eq,test]

def selectArray (us : List α) (G : Sheet α K) (outside ds : List α) :
    Option (α × Edit K) :=
  let t := eliminateArray us G outside
  let H := t.script.array us G
  (scan H t.count ds).map (fun (x,p) => (x, .seq t.script (clearArray us x H p)))

theorem selectArray_eq (us : List α) (G : Sheet α K) (xs ds : List α) :
    selectArray us G xs ds = selectRow G xs ds := by
  simp only [selectArray,eliminateArray_eq,Edit.array_eq,clearArray_eq,selectRow]

def weaveArray (us ds : List α) (G : Sheet α K) : List (List α) → Design α K
  | [] => ⟨.stay,[]⟩
  | xs :: L =>
    match selectArray us G (minus us xs) ds with
    | none => ⟨.stay,[]⟩
    | some (x,p) =>
      let t := weaveArray us ds (p.array us G).tail L
      ⟨.seq p (.rest t.script),x :: t.chosen⟩

theorem weaveArray_eq (us ds : List α) (G : Sheet α K) (L : List (List α)) :
    weaveArray us ds G L = weave us ds G L := by
  induction L generalizing G with
  | nil => rfl
  | cons xs L ih =>
    rw [weaveArray,weave,selectArray_eq]
    cases selectRow G (minus us xs) ds with
    | none => rfl
    | some t =>
      cases t
      simp only [Edit.array_eq,ih]


def solveMatrix (xs : List α) (G : Sheet α K) : Report α K :=
  let out := (plan xs).run (askMatrix G)
  let L := postorder xs out.rows
  let t := weaveArray xs xs G L
  let D := identity K G.length
  let indices := List.range G.length
  ⟨out.height,retained G.length out.height,padded G L,t.chosen,
    t.script.array indices D,t.script.undo.array indices D,t.script.array xs G⟩

theorem solveMatrix_eq (xs : List α) (G : Sheet α K) : solveMatrix xs G = optimize xs G := by
  simp only [solveMatrix,ask_eq,weaveArray_eq,Edit.array_eq,optimize,Edit.matrix]

theorem solveMatrix_correct [Ground α] (G : Sheet α K) (s : xs.Nodup) :
    let o := solveMatrix xs G
    Correct G (labels xs) o ∧
    (plan xs).calls (askMatrix G) ≤
      (o.depth.toNat+1)*indLimit xs.length o.depth.toNat := by
  rw [solveMatrix_eq,ask_eq]
  exact ⟨correct G s,(certified_optimum (sound G (labels xs)) s).2.2.2⟩

def rectangular {n : Nat} (G : Sheet (Fin n) K) : Report (Fin n) K :=
  solveMatrix (List.finRange n) G

theorem rectangular_correct {n : Nat} (G : Sheet (Fin n) K) :
    letI := Ground.ofList (List.finRange n) (List.nodup_finRange n) List.mem_finRange
    let o := rectangular G
    Correct G AllSet o ∧
    (plan (List.finRange n)).calls (askMatrix G) ≤
      (o.depth.toNat+1)*indLimit n o.depth.toNat := by
  letI := Ground.ofList (List.finRange n) (List.nodup_finRange n) List.mem_finRange
  have w := solveMatrix_correct G (List.nodup_finRange n)
  have e : labels (List.finRange n) = AllSet := s_ext.mpr
    (fun i => ⟨fun _ => True.intro,fun _ => List.mem_finRange i⟩)
  rw [e,List.length_finRange] at w
  exact w

end Depth.Oracle.Linear
