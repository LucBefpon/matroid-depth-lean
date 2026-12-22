/-
Input interface for the executable solver. Only a list of labels
and an independence test are needed. The mathematical rank is in
the correctness theorem, never an argument to the code.
-/
import Release
import Enumeration
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

def labels (xs : List α) : S α := fun i => i ∈ xs

@[simp] theorem mem_labels : x ∈ labels xs ↔ x ∈ xs := Iff.rfl

@[simp] theorem labels_nil : labels ([] : List α) = ∅ := by
  simp [s_ext]

theorem labels_cons : labels (x :: xs) = labels xs ∪ {x} := by
  simp [s_ext, or_comm]

theorem labels_append : labels (xs ++ ys) = labels xs ∪ labels ys := by
  simp [s_ext]

theorem labels_of (a : ∀ i, i ∈ xs ↔ i ∈ E) : labels xs = E := by
  exact s_ext.mpr a

def readBasis [DecidableEq α] (ask : List α → Bool) : List α → List α
  | [] => []
  | i :: xs =>
    let bs := readBasis ask xs
    if i ∈ bs then bs else if ask (i :: bs) then i :: bs else bs

def readRank [DecidableEq α] (ask : List α → Bool) (xs : List α) : Int :=
  (readBasis ask xs).length

def reduced (r : List α → Int) (xs : List α) : List α → Int :=
  let b := r xs
  fun ys => r (xs ++ ys) - b

variable [Ground α] {M : Mat α} {ask : List α → Bool} {r : List α → Int}

/-- The input test is needed only on distinct labels from the scope. -/
def SoundTest (M : Mat α) (E : S α) (ask : List α → Bool) :=
  ∀ xs, xs.Nodup → labels xs ⊆ E → (ask xs = true ↔ Indep M (labels xs))

def SoundRank (M : Mat α) (E : S α) (r : List α → Int) :=
  ∀ xs, labels xs ⊆ E → r xs = M (labels xs)

theorem labels_count (s : xs.Nodup) : n (labels xs) = (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp s
    have d : Disj (labels xs) {i} := by
      intro j m h
      rw [mem_one] at h
      exact a (h ▸ m)
    rw [labels_cons,d.add,ih b,n_one,List.length_cons]
    omega

theorem basis_step (b : Basis M E D) (x : α) :
    M (D ∪ {x}) = M (E ∪ {x}) := by
  have h := congrArg (fun N : Mat α => N {x}) b.con
  change (M ／ D) {x} = (M ／ E) {x} at h
  rw [con_r,con_r,b.2.2] at h
  omega

theorem SoundTest.basis [DecidableEq α] (a : SoundTest M E ask) (sub : labels xs ⊆ E) :
    (readBasis ask xs).Nodup ∧ Basis M (labels xs) (labels (readBasis ask xs)) := by
  induction xs with
  | nil =>
    simp only [readBasis,labels_nil]
    exact ⟨by simp,sub_refl _,Indep.empty _,rfl⟩
  | cons x xs ih =>
    rw [labels_cons] at sub
    obtain ⟨nd,b⟩ := ih (sub_trans (sub_left _ _) sub)
    have e := basis_step b x
    have f := b.1
    simp only [readBasis,labels_cons]
    by_cases hx : x ∈ readBasis ask xs
    · rw [ite_eq_left hx]
      rw [un_of_sub' (one_sub (show x ∈ labels (readBasis ask xs) from hx))] at e
      exact ⟨nd,sub_trans f (sub_left _ _),b.2.1,e⟩
    rw [ite_eq_right hx]
    have nx := List.nodup_cons.mpr ⟨hx,nd⟩
    have sc : labels (x :: readBasis ask xs) ⊆ labels xs ∪ {x} := by
      rw [labels_cons]
      exact un_sub (sub_trans f (sub_left _ _)) (sub_right _ _)
    have test := a _ nx (sub_trans sc sub)
    split
    · next hit => exact ⟨nx,sc,test.mp hit,by rw [labels_cons,e]⟩
    · next miss =>
      have drop := mt test.mpr miss
      rw [labels_cons] at drop
      have eq : M (labels (readBasis ask xs) ∪ {x}) = M (labels (readBasis ask xs)) :=
        Int.le_antisymm (Int.le_of_not_gt fun p => drop (b.2.1.augment p)) (M.mono (sub_left _ _))
      exact ⟨nd,sub_trans f (sub_left _ _),b.2.1,eq.symm.trans e⟩

theorem SoundTest.rank [DecidableEq α] (a : SoundTest M E ask) : SoundRank M E (readRank ask) := by
  intro xs s
  obtain ⟨p,b⟩ := a.basis s
  exact (labels_count p).symm.trans b.size

theorem SoundRank.reduced (a : SoundRank M E r) (s : labels xs ∪ Y ⊆ E) :
    SoundRank (M ／ labels xs) Y (reduced r xs) := by
  intro ys u
  unfold Run.reduced
  rw [a _ (by rw [labels_append]; exact sub_trans (un_sub (sub_left _ _)
    (sub_trans u (sub_right _ _))) s),a _ (sub_trans (sub_left _ _) s),labels_append,con_r]

end Depth.Oracle.Run
