/-
Finite sums on the same label universe as scopes. We use these to state
the explicit branch payments without assuming summation as a primitive.
-/
import Thin
import Enumeration
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


open Classical

variable {f g : α → Int}

noncomputable def tallyBy (X : S α) (f : α → Int) : List α → Int
  | [] => 0
  | i::xs => (if i ∈ X then f i else 0) + tallyBy X f xs

noncomputable def tally (X : S α) (f : α → Int) : Int :=
  tallyBy X f (Classical.choose (Ground.enumerate (AllSet : S α)))

theorem tally_nil (f : α → Int) : tally ∅ f = 0 := by
  unfold tally
  generalize Classical.choose _ = xs
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [tallyBy,ih]

omit [Ground α] in
theorem tallyBy_erase (s : i ∈ X) (f : α → Int) (xs : List α) :
    tallyBy X f xs = tallyBy (X \ {i}) f xs + Enumeration.count {i} xs * f i := by
  induction xs with
  | nil => simp [tallyBy,Enumeration.count]
  | cons j xs ih =>
    by_cases e : j = i
    · subst j
      simp [tallyBy,Enumeration.count,s,Int.add_mul,ih]; omega
    simp [tallyBy,Enumeration.count,e,ih]
    omega

theorem tally_erase (s : i ∈ X) (f : α → Int) :
    tally X f = tally (X \ {i}) f + f i := by
  obtain ⟨nd,w⟩ := Classical.choose_spec (Ground.enumerate (AllSet : S α))
  unfold tally
  rw [tallyBy_erase s,Enumeration.singleton nd ((w _).mpr mem_all),Int.one_mul]

theorem tally_mono {X : S α} (s : ∀ i, i ∈ X → f i ≤ g i) : tally X f ≤ tally X g := by
  by_cases z : X = ∅
  · rw [z,tally_nil,tally_nil]; omega
  obtain ⟨i,u⟩ := nonempty.mp z
  have := tally_mono (X:=X \ {i}) (fun j h => s j h.1)
  rw [tally_erase u f,tally_erase u g]
  have := s i u
  omega
termination_by (n X).toNat
decreasing_by rw [n_erase u]; have := n_pos z; omega

theorem tally_add {X : S α} (f g : α → Int) :
    tally X (fun i => f i + g i) = tally X f + tally X g := by
  by_cases z : X = ∅
  · rw [z,tally_nil,tally_nil,tally_nil]; omega
  obtain ⟨i,u⟩ := nonempty.mp z
  rw [tally_erase u,tally_erase u f,tally_erase u g,tally_add (X:=X \ {i}) f g]
  omega
termination_by (n X).toNat
decreasing_by rw [n_erase u]; have := n_pos z; omega

theorem tally_zero {X : S α} : tally X (fun _ => 0) = 0 := by
  have := tally_add (X:=X) (fun _ => 0) (fun _ => 0)
  change tally X (fun _ => 0) = _ at this
  omega

theorem tally_swap {X : S α} (f : α → α → Int) :
    tally X (fun i => tally Y (fun j => f i j)) = tally Y (fun j => tally X (fun i => f i j)) := by
  by_cases z : X = ∅
  · simp only [z,tally_nil,tally_zero]
  obtain ⟨i,u⟩ := nonempty.mp z
  rw [tally_erase u,tally_swap (X:=X \ {i}) f]
  have e : (fun j => tally X (fun i => f i j)) =
      fun j => tally (X \ {i}) (fun k => f k j) + f i j :=
    funext fun j => tally_erase u _
  rw [e,tally_add]
termination_by (n X).toNat
decreasing_by rw [n_erase u]; have := n_pos z; omega

theorem Separate.join_count {W : S α} (s : Separate W G) (B : S α) :
    tally W (fun i => n (G i ∩ B)) = n (joined G W ∩ B) := by
  by_cases z : W = ∅
  · rw [z,tally_nil,join_nil,show (∅ : S α) ∩ B = ∅ by sets,n_zero]
  obtain ⟨i,u⟩ := nonempty.mp z
  have dj : Disj (joined G (W \ {i}) ∩ B) (G i ∩ B) := (s.rest u).sym.shrink (by sets) (by sets)
  have nr := dj.add
  rw [show joined G (W \ {i}) ∩ B ∪ (G i ∩ B) = (joined G (W \ {i}) ∪ G i) ∩ B by sets,
    ← join_insert,split_one u] at nr
  rw [tally_erase u,(s.sub (sub_sd W {i})).join_count B,nr]
termination_by (n W).toNat
decreasing_by rw [n_erase u]; have := n_pos z; omega


theorem tally_congr {X : S α} (e : ∀ i, i ∈ X → f i = g i) :
    tally X f = tally X g :=
  Int.le_antisymm (tally_mono (fun _ h => Int.le_of_eq (e _ h)))
    (tally_mono (fun _ h => Int.le_of_eq (e _ h).symm))

theorem tally_split {X : S α} (s : Y ⊆ X) (f : α → Int) :
    tally X f = tally Y f + tally (X \ Y) f := by
  unfold tally
  generalize Classical.choose _ = xs
  induction xs with
  | nil => simp [tallyBy]
  | cons i xs ih =>
    by_cases e : i ∈ Y
    · simp [tallyBy,e,s e,ih]; omega
    simp [tallyBy,e,ih]
    omega

theorem Separate.tally_bound (p : Separate W G) (s : ∀ i, i ∈ W → n (G i \ Y) ≤ f i) :
    n (joined G W \ Y) ≤ tally W f := by
  have eq (Z : S α) : Z \ Y = Z ∩ (AllSet \ Y) := by sets
  rw [eq,← p.join_count]
  exact tally_mono (fun i v => by rw [← eq]; exact s i v)

theorem tally_survivors (s : Separate W G)
    (u : ∀ i, i ∈ W → n (G i)-f i ≤ n (G i ∩ Y)) :
    n (joined G W \ Y) ≤ tally W f := by
  apply s.tally_bound
  intro i t
  have := u i t
  rw [show G i \ Y = G i \ (G i ∩ Y) by sets,n_sd (by sets)]
  omega

end Depth.Oracle
