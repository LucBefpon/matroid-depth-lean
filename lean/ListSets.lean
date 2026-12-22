/-
List operations used by the verified reduction. All filters preserve
the input order and duplicate-free lists.
-/
import RunRelease
import Guide
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

theorem labels_single (x : α) : labels [x] = {x} := by
  rw [labels_cons,labels_nil,empty_un]

theorem filter_nd {p : α → Bool} (u : xs.Nodup) : (xs.filter p).Nodup :=
  u.sublist List.filter_sublist

theorem join_nd (a : xs.Nodup) (b : ys.Nodup) (d : Disj (labels xs) (labels ys)) :
    (xs ++ ys).Nodup := by
  refine List.nodup_append.mpr ⟨a,b,?_⟩
  intro x p y q e
  subst y
  exact d p q

theorem labels_group (blocks : α → List α) (xs : List α) :
    labels (xs.flatMap blocks) = joined (fun i => labels (blocks i)) (labels xs) := by
  exact s_ext.mpr fun i => List.mem_flatMap

theorem filter_in {p : α → Bool} : labels (xs.filter p) ⊆ labels xs :=
  fun _ m => (List.mem_filter.mp m).1

theorem keep_iff {p : α → Bool} :
    x ∈ labels (xs.filter p) ↔ x ∈ labels xs ∧ p x = true := List.mem_filter

variable [DecidableEq α]
variable {bs ds is js ps qs rs : List α}
variable {I J L P Q R T : S α}
variable {F G : α → S α} {i y z : α}

def minus (xs ys : List α) : List α := xs.filter fun z => !(ys.contains z)
def meet (xs ys : List α) : List α := xs.filter fun z => ys.contains z
def incl (xs ys : List α) : Bool := xs.all (fun z => ys.contains z)
def separate (xs ys : List α) : Bool := xs.all (fun z => !(ys.contains z))

theorem labels_minus : labels (minus xs ys) = labels xs \ labels ys := by
  simp [minus,s_ext]

theorem labels_meet : labels (meet xs ys) = labels xs ∩ labels ys := by
  simp [meet,s_ext]

theorem incl_iff : incl xs ys = true ↔ labels xs ⊆ labels ys := by
  simp [incl,sub_iff]

theorem separate_iff : separate xs ys = true ↔ Disj (labels xs) (labels ys) := by
  simp [separate,dj_iff]

theorem minus_nd (ys : List α) (nd : xs.Nodup) : (minus xs ys).Nodup :=
  filter_nd nd

theorem meet_nd (ys : List α) (nd : xs.Nodup) : (meet xs ys).Nodup :=
  filter_nd nd

def askRank (r : List α → Int) (xs : List α) : Bool := r xs == (xs.length : Int)

def basisOf (r : List α → Int) := readBasis (askRank r)

variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}


omit [DecidableEq α] in
theorem SoundRank.test (a : SoundRank M E r) : SoundTest M E (askRank r) := by
  intro xs nd sub
  simp only [askRank,beq_iff_eq,a xs sub,Indep,labels_count nd]

theorem SoundRank.base (a : SoundRank M E r) (s : labels xs ⊆ E) :
    (basisOf r xs).Nodup ∧ Basis M (labels xs) (labels (basisOf r xs)) :=
  a.test.basis s

theorem SoundRank.after_delete (a : SoundRank M E r) (s : labels xs ⊆ E) (ys : List α) :
    SoundRank M (labels (Run.minus xs ys)) r :=
  a.restrict (sub_trans filter_in s)

theorem SoundRank.after_contract (a : SoundRank M (labels xs) r) (s : labels bs ⊆ labels xs) :
    SoundRank (M ／ labels bs) (labels (minus xs bs)) (Run.reduced r bs) :=
  a.reduced (by rw [labels_minus]; sets)

omit [DecidableEq α] in
theorem labels_le (nd : xs.Nodup) (s : labels xs ⊆ labels ys) (u : ys.Nodup) :
    xs.length ≤ ys.length := by
  have := n_mono s
  rw [labels_count nd,labels_count u] at this
  omega

end Depth.Oracle.Run
