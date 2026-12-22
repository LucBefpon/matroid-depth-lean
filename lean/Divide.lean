/-
Explicit enumeration of the two-sided splits in the recurrence.
-/
import ReadRanks
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

def cuts : List α → List (List α × List α)
  | [] => [([], [])]
  | i :: xs =>
    let prev := cuts xs
    prev.map (fun t => (i :: t.1,t.2)) ++ prev.map (fun t => (t.1,i :: t.2))

def live (xs : List α) :=
  (cuts xs).filter fun t => !t.1.isEmpty && !t.2.isEmpty

theorem cuts_zero : cuts ([] : List α) = [([],[])] := rfl

theorem cuts_next : (ys,zs) ∈ cuts (x :: xs) ↔
    (∃ as, (as,zs) ∈ cuts xs ∧ x :: as = ys) ∨
    (∃ bs, (ys,bs) ∈ cuts xs ∧ x :: bs = zs) := by
  simp [cuts]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨a,b,m,rfl,z⟩
    exact ⟨b,m,z⟩
  · rintro ⟨b,m,z⟩
    exact ⟨ys,b,m,rfl,z⟩

theorem count_cuts (xs : List α) : (cuts xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [cuts,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]
    omega

theorem labels_empty : labels xs = ∅ ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons i is => simp [labels_cons,s_ext]; exact ⟨i,fun _ => rfl⟩

theorem cuts_valid (p : (ys,zs) ∈ cuts xs) (nd : xs.Nodup) :
    ys.Nodup ∧ zs.Nodup ∧ Disj (labels ys) (labels zs) ∧ labels ys ∪ labels zs = labels xs := by
  induction xs generalizing ys zs with
  | nil =>
    simp only [cuts,List.mem_singleton,Prod.mk.injEq] at p
    obtain ⟨rfl,rfl⟩ := p
    refine ⟨by simp,by simp,?_,?_⟩ <;> simp [labels_nil,dj_iff]
  | cons i xs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have n : i ∉ labels xs := a
    rw [labels_cons]
    rcases cuts_next.mp p with ⟨us,h,rfl⟩|⟨us,h,rfl⟩
    · obtain ⟨u,v,d,c⟩ := ih h b
      rw [← c] at n
      rw [labels_cons]
      exact ⟨List.nodup_cons.mpr ⟨fun j => n (Or.inl j),u⟩,v,by sets,by sets⟩
    · obtain ⟨u,v,d,c⟩ := ih h b
      rw [← c] at n
      rw [labels_cons]
      exact ⟨u,List.nodup_cons.mpr ⟨fun j => n (Or.inr j),v⟩,by sets,by sets⟩

theorem cuts_all (dj : Disj A B) (eq : A ∪ B = labels xs) :
    ∃ ys zs, (ys,zs) ∈ cuts xs ∧ labels ys = A ∧ labels zs = B := by
  induction xs generalizing A B with
  | nil =>
    rw [labels_nil] at eq
    exact ⟨[],[],by simp [cuts],by rw [labels_nil]; sets,by rw [labels_nil]; sets⟩
  | cons i xs ih =>
    rw [labels_cons] at eq
    obtain ⟨ys,zs,a,e,f⟩ := ih
      (dj.shrink (show A ∩ labels xs ⊆ A by sets) (show B ∩ labels xs ⊆ B by sets)) (by sets)
    have u : i ∈ A ∪ B := by rw [eq]; exact Or.inr rfl
    rcases u with x|y
    · change i ∈ A at x
      exact ⟨i::ys,zs,cuts_next.mpr (Or.inl ⟨ys,a,rfl⟩),by rw [labels_cons,e]; sets,by rw [f]; sets⟩
    · change i ∈ B at y
      exact ⟨ys,i::zs,cuts_next.mpr (Or.inr ⟨zs,a,rfl⟩),by rw [e]; sets,by rw [labels_cons,f]; sets⟩

theorem live_iff : (ys,zs) ∈ live xs ↔
    (ys,zs) ∈ cuts xs ∧ labels ys ≠ ∅ ∧ labels zs ≠ ∅ := by
  simp [live,labels_empty]

theorem live_all (dj : Disj A B) (eq : A ∪ B = labels xs) (a : A ≠ ∅) (b : B ≠ ∅) :
    ∃ ys zs, (ys,zs) ∈ live xs ∧ labels ys = A ∧ labels zs = B := by
  obtain ⟨ys,zs,c,e,f⟩ := cuts_all dj eq
  exact ⟨ys,zs,live_iff.mpr ⟨c,e ▸ a,f ▸ b⟩,e,f⟩

theorem live_valid [Ground α] (nd : xs.Nodup) (p : (ys,zs) ∈ live xs) :
    ys.Nodup ∧ zs.Nodup ∧ Disj (labels ys) (labels zs) ∧ labels ys ∪ labels zs = labels xs ∧
    ys.length < xs.length ∧ zs.length < xs.length := by
  obtain ⟨c,a,b⟩ := live_iff.mp p
  obtain ⟨u,v,d,e⟩ := cuts_valid c nd
  refine ⟨u,v,d,e,?_⟩
  have w := d.add
  rw [e,labels_count u,labels_count v,labels_count nd] at w
  have la := n_pos a
  have lb := n_pos b
  rw [labels_count u] at la
  rw [labels_count v] at lb
  omega

end Depth.Oracle.Run
