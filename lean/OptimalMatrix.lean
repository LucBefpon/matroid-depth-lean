/-
The end-to-end theorem for matrices. Neither a matroid, a rank oracle,
a starting basis nor a bound on the depth is part of the input.
-/
import Weave
import Multiplier
import Optimize
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

variable {L : List (List α)} {d : Int}

theorem within_product (G : Sheet α K) (E : S α) (D : SquareRows K) :
    Within E (product D G) G := by
  apply Within.of_rows
  intro v m
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
  exact ⟨_,combination_span _ _,Agrees.refl _ _⟩

def retained (m : Nat) (d : Int) := max d (if m = 0 then 0 else 1)

structure Report (α K : Type) [Field K] where
  depth : Int
  height : Int
  scopes : List (List α)
  pivots : List α
  matrix : SquareRows K
  inverse : SquareRows K
  transformed : Sheet α K

def optimize [DecidableEq α] [DecidableEq K] (xs : List α) (G : Sheet α K) :
    Report α K :=
  let out := (plan xs).run (test G)
  let L := postorder xs out.rows
  let t := weave xs xs G L
  ⟨out.height,retained G.length out.height,padded G L,t.chosen,
    t.script.matrix G.length,t.script.undo.matrix G.length,t.script.run G⟩

def Optimal (G : Sheet α K) (E : S α) (o : Report α K) :=
  ∀ (B C : SquareRows K), product C B = identity K G.length →
  ∀ L d, Forest (product B G) E L d →
    o.depth ≤ d ∧ o.height ≤ retained G.length d

variable [Ground α]

theorem Forest.inverse_bound {B C : SquareRows K}
    (p : Forest (product B G) E L d) (inv : product C B = identity K G.length) :
    HasTree (columns G) E d := by
  apply p.competitor _ (within_product _ _ _)
  have t := within_product (product B G) E C
  rwa [product_compose,inv,product_left] at t

theorem optimal_of_exact {o : Report α K} (a : Exact (columns G) E o.depth)
    (e : o.height = retained G.length o.depth) : Optimal G E o := by
  intro B C inv L d p
  have t := a.2 _ (p.inverse_bound inv)
  refine ⟨t,?_⟩
  rw [e,retained,retained]
  omega

structure Correct (G : Sheet α K) (E : S α) (o : Report α K) : Prop where
  exactDepth : Exact (columns G) E o.depth
  height : o.height = retained G.length o.depth
  sizes : o.matrix.length = G.length ∧ o.inverse.length = G.length ∧
    o.transformed.length = G.length
  left : product o.inverse o.matrix = identity K G.length
  right : product o.matrix o.inverse = identity K G.length
  apply : product o.matrix G = o.transformed
  restore : product o.inverse o.transformed = G
  rowForest : Forest o.transformed E o.scopes o.depth
  triangular : Triangular o.transformed o.pivots
  chosen : o.pivots.Nodup ∧ labels o.pivots ⊆ E ∧
    (o.pivots.length : Int) = columns G E
  best : Optimal G E o

theorem correct [DecidableEq α] [DecidableEq K] (G : Sheet α K) (s : xs.Nodup) :
    Correct G (labels xs) (optimize xs G) := by
  let out := (plan xs).run (test G)
  let t := weave xs xs G (postorder xs out.rows)
  obtain ⟨_,cert,opt,_⟩ := certified_optimum (sound G (labels xs)) s
  obtain ⟨f,h,b⟩ := fits_answer cert s (sub_refl _) rfl
  have inv := t.script.mul_inverse G.length
  have image := t.script.mul_run G
  refine ⟨opt,rfl,⟨t.script.square _,t.script.undo.square _,t.script.length _⟩,inv.1,inv.2,
    image,?_,f,h,b,optimal_of_exact opt rfl⟩
  change product (t.script.undo.matrix G.length) (t.script.run G) = _
  rw [← image,product_compose,inv.1,product_left]

omit [Ground α] in
theorem all_matrices [DecidableEq α] [DecidableEq K] (G : Sheet α K)
    (s : xs.Nodup) (all : ∀ i, i ∈ xs) :
    letI := Ground.ofList xs s all
    Correct G AllSet (optimize xs G) := by
  letI := Ground.ofList xs s all
  have e : labels xs = AllSet :=
    s_ext.mpr (fun x => ⟨fun _ => True.intro,fun _ => all x⟩)
  rw [← e]
  exact correct G s

end Depth.Oracle.Linear
