/-
Each scope gets a pivot in a prescribed spanning set. The remaining
rows vanish on all input labels and may be placed in isolation.
-/
import RowChoice
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

variable {L R : List (List α)} {us ds : List α} {d : Int}

structure Design (α K : Type) [Field K] where
  script : Edit K
  chosen : List α

inductive Triangular : Sheet α K → List α → Prop where
  | done (G : Sheet α K) : Triangular G []
  | step {v : α → K} {x : α} {G : Sheet α K} {xs : List α}
      (unit : v x = 1) (clear : ∀ u, u ∈ G → u x = 0) (next : Triangular G xs) :
      Triangular (v :: G) (x :: xs)

def weave [DecidableEq α] [DecidableEq K] (us ds : List α) (G : Sheet α K) :
    List (List α) → Design α K
  | [] => ⟨.stay,[]⟩
  | xs :: L =>
    match selectRow G (minus us xs) ds with
    | none => ⟨.stay,[]⟩
    | some (x,p) =>
      let t := weave us ds (p.run G).tail L
      ⟨.seq p (.rest t.script),x :: t.chosen⟩

def padded (G : Sheet α K) (L : List (List α)) : List (List α) :=
  L ++ List.replicate (G.length - L.length) []

structure Made (E D P : S α) (G : Sheet α K) (L : List (List α))
    (t : Design α K) : Prop where
  fits : Fits E (t.script.run G) (padded G L)
  triangular : Triangular (t.script.run G) t.chosen
  length : t.chosen.length = L.length
  distinct : t.chosen.Nodup
  inside : labels t.chosen ⊆ D \ P

theorem blanks (z : ∀ v, v ∈ G → Vanish v E) : Fits E G (List.replicate G.length []) := by
  induction G with
  | nil => exact .nil
  | cons v G ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons ((z v List.mem_cons_self).shrink (sub_sd _ _))
      (ih fun u m => z _ (List.mem_cons_of_mem v m))

variable [Ground α]

theorem Cuts.end_rows (c : Cuts H P G) (s : P ⊆ E) (e : columns H P = columns H E) :
    ∀ v, v ∈ G → Vanish v E := by
  intro v m x k
  obtain ⟨h,z⟩ := (c v).mp (Span.row m)
  apply Classical.byContradiction
  intro no
  have up : Gain H P x := ⟨v,h,z,no⟩
  have := gain_iff.mp up
  have := (columns H).mono (un_sub s (one_sub k))
  omega

variable [DecidableEq α] [DecidableEq K]

theorem weave_ok (r : Ready (columns H) (labels us) P L)
    (c : Cuts H P G) (s : labels ds ⊆ labels us)
    (b : columns H (labels ds) = columns H (labels us)) :
    Made (labels us) (labels ds) P G L (weave us ds G L) := by
  induction L generalizing P G with
  | nil =>
    have e := r.rank
    simp only [List.length_nil,Int.ofNat_zero,Int.add_zero] at e
    rw [weave]
    refine ⟨?_,.done _,rfl,List.nodup_nil,?_⟩
    · change Fits _ G (padded G [])
      rw [padded,List.nil_append,List.length_nil,Nat.sub_zero]
      exact blanks (c.end_rows r.inside e)
    exact fun _ m => False.elim (List.not_mem_nil m)
  | cons xs L ih =>
    obtain ⟨x,p,v,J,q,t,z,h,m,a,w⟩ := choose_ok r c s b
    have g := ih w a
    have f : x ∉ P := by
      intro k
      have y := w.rank
      rw [un_of_sub' (one_sub k)] at y
      have e := r.rank
      rw [List.length_cons] at e
      omega
    have n : x ∉ (weave us ds J L).chosen := fun i => (g.inside i).2 (Or.inr rfl)
    have cl : ∀ u, u ∈ (weave us ds J L).script.run J → u x = 0 := by
      intro u i
      have k := ((weave us ds J L).script.same J u).mp (Span.row i)
      exact ((a u).mp k).2 (Or.inr rfl)
    have ln := p.length G
    rw [t,List.length_cons] at ln
    have eq : padded G (xs :: L) = xs :: padded J L := by
      rw [padded,padded,List.length_cons,← ln,Nat.succ_sub_succ_eq_sub,List.cons_append]
    rw [weave,q]
    simp only [t,List.tail_cons]
    constructor
    · rw [Edit.run,t,Edit.run,eq]
      exact .cons z g.fits
    · rw [Edit.run,t,Edit.run]
      exact .step h cl g.triangular
    · rw [List.length_cons,List.length_cons,g.length]
    · exact List.nodup_cons.mpr ⟨n,g.distinct⟩
    · rw [labels_cons]
      have := g.inside
      sets

theorem fits_answer {out : Answer α} (cert : Realizes (columns G) (labels us) out)
    (nd : us.Nodup) (s : labels ds ⊆ labels us)
    (b : columns G (labels ds) = columns G (labels us)) :
    let L := postorder us out.rows
    let t := weave us ds G L
    Forest (t.script.run G) (labels us) (padded G L) out.height ∧
      Triangular (t.script.run G) t.chosen ∧ t.chosen.Nodup ∧ labels t.chosen ⊆ labels ds ∧
      (t.chosen.length : Int) = columns G (labels us) := by
  have w := weave_ok (start cert nd) (Cuts.initial G) s b
  have eq : (postorder us out.rows).Perm out.rows := List.mergeSort_perm _ _
  refine ⟨⟨w.fits,more_blanks (rows_perm eq cert.sets) _,cert.tree.nonneg,?_⟩,
    w.triangular,w.distinct,sub_trans w.inside (sub_sd _ _),?_⟩
  · intro i m
    rw [padded,use_append,use_none,use_perm _ eq,Int.add_zero]
    exact cert.short i m
  · rw [w.length,eq.length_eq,cert.length]

theorem prescribed {out : Answer α} (cert : Realizes (columns G) (labels us) out)
    (nd : us.Nodup) (b : Basis (columns G) (labels us) (labels ds)) :
    let t := weave us ds G (postorder us out.rows)
    labels t.chosen = labels ds := by
  obtain ⟨_,_,u,s,e⟩ := fits_answer cert nd b.1 b.2.2
  apply eq_of_card s
  rw [labels_count u,e,b.size]
  exact Int.le_refl _

end Depth.Oracle.Linear
