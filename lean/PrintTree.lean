/-
An executable result is a height and a list, with repetitions, of the
labels below each edge. The checker here proves laminarity, edge count,
all path inequalities and the height bound for that very list.
-/
import Divide
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

structure Answer (α : Type) where
  height : Int
  rows : List (List α)
  deriving Repr

def chain (xs : List α) (k : Int) : Answer α :=
  ⟨k, List.replicate k.toNat xs⟩

def merge (xs : List α) (k : Int) (left right : Answer α) : Answer α :=
  ⟨k + max left.height right.height,
    List.replicate k.toNat xs ++ (left.rows ++ right.rows)⟩

variable {L R : List (List α)} {l r : Answer α}

structure Rows (E : S α) (L : List (List α)) : Prop where
  sub : ∀ ⦃row⦄, row ∈ L → labels row ⊆ E
  laminar : ∀ ⦃a⦄, a ∈ L → ∀ ⦃b⦄, b ∈ L →
    Hit (labels a) (labels b) → labels a ⊆ labels b ∨ labels b ⊆ labels a

theorem Rows.blank (E : S α) : Rows E [] := by
  constructor <;> simp

theorem Rows.join (u : Rows A L) (v : Rows B R) (d : Disj A B) : Rows (A ∪ B) (L ++ R) := by
  constructor
  · intro row m
    rcases List.mem_append.mp m with h|h
    · exact sub_trans (u.sub h) (sub_left _ _)
    · exact sub_trans (v.sub h) (sub_right _ _)
  · intro a ha b hb h
    rcases List.mem_append.mp ha with i|i <;> rcases List.mem_append.mp hb with j|j
    · exact u.laminar i j h
    · exact False.elim ((d.shrink (u.sub i) (v.sub j)).not_hit h)
    · exact False.elim ((d.sym.shrink (v.sub i) (u.sub j)).not_hit h)
    · exact v.laminar i j h

theorem Rows.add (u : Rows (labels xs) L) (k : Nat) :
    Rows (labels xs) (List.replicate k xs ++ L) := by
  constructor
  · intro row m
    rcases List.mem_append.mp m with h|h
    · rw [(List.mem_replicate.mp h).2]
      exact sub_refl _
    · exact u.sub h
  · intro a ha b hb h
    rcases List.mem_append.mp ha with i|i <;> rcases List.mem_append.mp hb with j|j
    · rw [(List.mem_replicate.mp i).2,(List.mem_replicate.mp j).2]
      exact Or.inl (sub_refl _)
    · rw [(List.mem_replicate.mp i).2]
      exact Or.inr (u.sub j)
    · rw [(List.mem_replicate.mp j).2]
      exact Or.inl (u.sub i)
    · exact u.laminar i j h

open Classical in
noncomputable def useCount (Y : S α) : List (List α) → Int
  | [] => 0
  | xs :: rest => (if Hit Y (labels xs) then 1 else 0) + useCount Y rest

theorem use_append (Y : S α) (L R : List (List α)) :
    useCount Y (L ++ R) = useCount Y L + useCount Y R := by
  induction L with
  | nil => simp [useCount]
  | cons xs L ih => simp only [List.cons_append,useCount,ih]; omega

theorem use_replicate_hit (k : Nat) (m : Hit Y (labels xs)) :
    useCount Y (List.replicate k xs) = k := by
  induction k with
  | zero => simp [useCount]
  | succ k ih => rw [List.replicate_succ,useCount,ite_eq_left m,ih]; omega

theorem use_replicate_miss (k : Nat) (m : ¬ Hit Y (labels xs)) :
    useCount Y (List.replicate k xs) = 0 := by
  induction k with
  | zero => simp [useCount]
  | succ k ih => rw [List.replicate_succ,useCount,ite_eq_right m,ih]; omega

theorem use_nn (Y : S α) (L : List (List α)) : 0 ≤ useCount Y L := by
  induction L with
  | nil => simp [useCount]
  | cons xs L ih => rw [useCount]; split <;> omega

theorem Rows.localize (u : Rows E L) (Y : S α) : useCount Y L = useCount (Y ∩ E) L := by
  induction L with
  | nil => rfl
  | cons xs L ih =>
    have s := u.sub (List.mem_cons_self (a := xs) (l := L))
    have hit : Hit Y (labels xs) ↔ Hit (Y ∩ E) (labels xs) := by sets
    have tail : Rows E L := ⟨fun _ i => u.sub (List.mem_cons_of_mem xs i),
      fun _ i _ j => u.laminar (List.mem_cons_of_mem xs i) (List.mem_cons_of_mem xs j)⟩
    rw [useCount,useCount,ih tail]
    by_cases w : Hit Y (labels xs)
    · rw [ite_eq_left w,ite_eq_left (hit.mp w)]
    · rw [ite_eq_right w,ite_eq_right (mt hit.mpr w)]

theorem Rows.miss (u : Rows E L) (m : x ∉ E) : useCount {x} L = 0 := by
  induction L with
  | nil => rfl
  | cons xs L ih =>
    have s := u.sub (List.mem_cons_self (a := xs) (l := L))
    have hit : ¬Hit {x} (labels xs) := by sets
    have tail : Rows E L := ⟨fun _ i => u.sub (List.mem_cons_of_mem xs i),
      fun _ i _ j => u.laminar (List.mem_cons_of_mem xs i) (List.mem_cons_of_mem xs j)⟩
    rw [useCount,ite_eq_right hit,ih tail,Int.zero_add]

variable [Ground α] {M : Mat α}

structure Realizes (M : Mat α) (E : S α) (out : Answer α) : Prop where
  tree : HasTree M E out.height
  sets : Rows E out.rows
  length : (out.rows.length : Int) = M E
  union : ∀ Y, Y ⊆ E → M Y ≤ useCount Y out.rows
  short : ∀ x, x ∈ E → useCount {x} out.rows ≤ out.height

theorem chain_valid (M : Mat α) (xs : List α) :
    Realizes M (labels xs) (chain xs (M (labels xs))) := by
  have g := M.nonneg (labels xs)
  unfold chain
  constructor
  · exact HasTree.rank _ _
  · simpa using (Rows.blank (labels xs)).add (M (labels xs)).toNat
  · simp only [List.length_replicate,Int.toNat_of_nonneg g]
  · intro Y s
    by_cases h : Y = ∅
    · rw [h,M.zero]; apply use_nn
    obtain ⟨x,m⟩ := nonempty.mp h
    have hit : Hit Y (labels xs) := ⟨x,m,s m⟩
    simp only [use_replicate_hit _ hit,Int.toNat_of_nonneg g]
    exact M.mono s
  · intro x m
    have hit : Hit {x} (labels xs) := ⟨x,rfl,m⟩
    simp only [use_replicate_hit _ hit,Int.toNat_of_nonneg g, Int.le_refl]

theorem Realizes.merge (d : Disj A B) (e : A ∪ B = labels xs)
    (p : Realizes (M ／ B) A l) (q : Realizes (M ／ A) B r) :
    Realizes M (labels xs) (Run.merge xs (connect M A B) l r) := by
  have nn : 0 ≤ connect M A B := by
    unfold connect
    have h := M.subadd A B
    omega
  unfold Run.merge
  constructor
  · rw [← e]
    exact (prefix_join d (p.tree.mono (Int.le_max_left _ _))
      (q.tree.mono (Int.le_max_right _ _))).mono (Int.le_of_eq (Int.add_comm _ _))
  · have z := p.sets.join q.sets d
    rw [e] at z
    exact z.add _
  · simp only [List.length_append,List.length_replicate,Int.natCast_add,
      Int.toNat_of_nonneg nn,p.length,q.length,con_r,← e]
    rw [un_comm B A]
    unfold connect
    omega
  · intro Y s
    by_cases h : Y = ∅
    · rw [h,M.zero]; apply use_nn
    obtain ⟨x,m⟩ := nonempty.mp h
    have hit : Hit Y (labels xs) := ⟨x,m,s m⟩
    simp only [use_append,use_replicate_hit _ hit,Int.toNat_of_nonneg nn]
    rw [p.sets.localize Y,q.sets.localize Y]
    have a := p.union (Y ∩ A) (by sets)
    have b := q.union (Y ∩ B) (by sets)
    rw [con_r] at a b
    have g := M.sm (B ∪ (Y ∩ A)) (A ∪ (Y ∩ B))
    rw [show (B ∪ (Y ∩ A)) ∪ (A ∪ (Y ∩ B)) = A ∪ B by sets,
      show (B ∪ (Y ∩ A)) ∩ (A ∪ (Y ∩ B)) = Y by sets] at g
    unfold connect
    omega
  · intro x m
    have hit : Hit {x} (labels xs) := ⟨x,rfl,m⟩
    simp only [use_append,use_replicate_hit _ hit,Int.toNat_of_nonneg nn]
    rw [← e,mem_un] at m
    rcases m with a|b
    · rw [q.sets.miss (d a)]
      have w := p.short x a
      omega
    · rw [p.sets.miss (d.sym b)]
      have w := q.short x b
      omega

end Depth.Oracle.Run
