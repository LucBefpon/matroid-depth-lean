/-
A finite test for one omitted component. For two flats both missing
the omitted index, count how many of its witnesses avoid their union.
-/
import Guard
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable [DecidableEq α]
variable {bs ds is js ps qs rs : List α}
variable {I J L P Q R T : S α}
variable {F G : α → S α} {i y z : α}


def closedTest (w : List α → Int) (is ps : List α) : Bool :=
  is.all fun z => ps.contains z || decide (w ps < w (z :: ps))

def flats (w : List α → Int) (is : List α) (i : α) : List (List α) :=
  (subsets is).filter fun ps => !(ps.contains i) && closedTest w is ps

def away (js ps qs : List α) := minus js (ps ++ qs)

def pairsCheck (w : List α → Int) (is js : List α) (i : α) (H : Nat) : Bool :=
  let f := flats w is i
  f.all fun ps => f.all fun qs => decide (H+1 ≤ (away js ps qs).length)

variable {w : List α → Int} {f : S α → Int}

def Reads (f : S α → Int) (I : S α) (w : List α → Int) :=
  ∀ ps, labels ps ⊆ I → w ps = f (labels ps)

theorem closed_iff (ok : Reads f (labels is) w) (s : labels ps ⊆ labels is) :
    closedTest w is ps = true ↔ Flat f (labels is) (labels ps) := by
  simp only [closedTest,List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem,decide_eq_true_eq]
  have h (i : α) (m : i ∈ is) : w ps < w (i::ps) ↔ f (labels ps) < f (labels ps ∪ {i}) := by
    rw [ok _ s,ok _ (by rw [labels_cons]; exact un_sub s (one_sub m)),labels_cons]
  constructor
  · intro a
    exact ⟨s,fun i m n => (h i m).mp ((a i m).resolve_left n)⟩
  · intro a i m
    by_cases n : i ∈ ps
    · exact Or.inl n
    exact Or.inr ((h i m).mpr (a.2 i m n))

theorem is_flat (ok : Reads f (labels is) w) (nd : is.Nodup) (m : ps ∈ flats w is i) :
    Flat f (labels is) (labels ps) ∧ i ∉ labels ps := by
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  simp at b
  exact ⟨(closed_iff ok (listed nd a).2).mp b.2,b.1⟩

theorem flat_all (ok : Reads f (labels is) w) (a : Flat f (labels is) P) (n : i ∉ P) :
    ∃ ps, ps ∈ flats w is i ∧ labels ps = P := by
  obtain ⟨ps,m,e⟩ := subsets_all a.1
  have h : Flat f (labels is) (labels ps) := e.symm ▸ a
  have u := (closed_iff ok h.1).mpr h
  have v : i ∉ ps := show i ∉ labels ps by rwa [e]
  exact ⟨ps,List.mem_filter.mpr ⟨m,by simp [v,u]⟩,e⟩

variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}


theorem away_count (nd : js.Nodup) :
    n (labels js \ (labels ps ∪ labels qs)) = ((away js ps qs).length : Int) := by
  have p := labels_count (minus_nd (ps ++ qs) nd)
  rwa [labels_minus,labels_append] at p

theorem pair_test (ok : Reads f (labels is) w) (nd : is.Nodup) (sub : js.Nodup) :
    pairsCheck w is js i H = true ↔
    ∀ P Q, Flat f (labels is) P → Flat f (labels is) Q → i ∉ P ∪ Q →
      ((H+1 : Nat) : Int) ≤ n (labels js \ (P ∪ Q)) := by
  simp only [pairsCheck,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro a P Q p q y
    obtain ⟨ps,h,e⟩ := flat_all ok p (show i ∉ P from fun z => y (Or.inl z))
    obtain ⟨qs,g,d⟩ := flat_all ok q (show i ∉ Q from fun z => y (Or.inr z))
    rw [← e,← d,away_count sub]
    exact Int.ofNat_le.mpr (a _ h _ g)
  · intro a ps p qs q
    obtain ⟨v,x⟩ := is_flat ok nd p
    obtain ⟨u,y⟩ := is_flat ok nd q
    have h := a _ _ v u (by sets)
    rw [away_count sub] at h
    exact Int.ofNat_le.mp h

end Depth.Oracle.Run
