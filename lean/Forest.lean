/-
Refine a laminar family of edge scopes to a rooted forest of edges.
G i consists of the descendants of i including i. This makes order
on equal scopes explicit and permits cuts inside long chains.
-/
import Thin
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


structure Forest (R : S α) (F G : α → S α) : Prop where
  rows : ∀ i, i ∈ R → G i ⊆ R
  self : ∀ i, i ∈ R → i ∈ G i
  labels : ∀ ⦃i⦄, i ∈ R → ∀ ⦃j⦄, j ∈ G i → F j ⊆ F i
  down : ∀ ⦃i⦄, i ∈ R → ∀ ⦃j⦄, j ∈ G i → G j ⊆ G i
  anti : ∀ ⦃i⦄, i ∈ R → ∀ ⦃j⦄, j ∈ G i → i ∈ G j → i = j
  cmp : ∀ ⦃i⦄, i ∈ R → ∀ ⦃j⦄, j ∈ R → Hit (F i) (F j) → i ∈ G j ∨ j ∈ G i

theorem label_order (R : S α) :
    ∃ k : α → Int, (∀ i, i ∈ R → k i < n R) ∧
        ∀ i, i ∈ R → ∀ j, j ∈ R → k i = k j → i = j := by
  classical
  by_cases z : R = ∅
  · subst R
    exact ⟨fun _ => 0,fun _ a => False.elim a,fun _ a => False.elim a⟩
  obtain ⟨i,h⟩ := nonempty.mp z
  obtain ⟨k,b,inj⟩ := label_order (R \ {i})
  have t := n_erase h
  refine ⟨fun j => if j = i then n (R \ {i}) else k j,?_,?_⟩
  · intro j p
    dsimp only
    split
    · omega
    · rename_i g; have := b j ⟨p,g⟩; omega
  intro j p l q
  by_cases e : j = i <;> by_cases f : l = i
  · exact fun _ => e.trans f.symm
  · have := b l ⟨q,f⟩
    simp only [e,ite_true,f,ite_false]
    omega
  · have := b j ⟨p,e⟩
    simp only [f,ite_true,e,ite_false]
    omega
  simp only [e,f,ite_false]
  exact inj j ⟨p,e⟩ l ⟨q,f⟩
termination_by (n R).toNat
decreasing_by rw [n_erase h]; have := n_pos z; omega

theorem Lam.forest (l : Lam R F) : ∃ G, Forest R F G := by
  obtain ⟨k,_,inj⟩ := label_order R
  let G (i : α) : S α := fun j => j ∈ R ∧ F j ⊆ F i ∧ (F i ⊆ F j → k i ≤ k j)
  refine ⟨G,fun _ _ _ p => p.1,fun _ h => ⟨h,sub_refl _,fun _ => Int.le_refl _⟩,
    fun _ _ _ p => p.2.1,?_,?_,?_⟩
  · intro i _ j a u b
    refine ⟨b.1,sub_trans b.2.1 a.2.1,?_⟩
    intro t
    exact Int.le_trans (a.2.2 (sub_trans t b.2.1)) (b.2.2 (sub_trans a.2.1 t))
  · intro i h j p q
    exact inj _ h _ p.1 (Int.le_antisymm (p.2.2 q.2.1) (q.2.2 p.2.1))
  intro i p j q s
  have cmp : F i ⊆ F j ∨ F j ⊆ F i := l p q s
  change (_ ∧ _ ∧ (_ → _)) ∨ (_ ∧ _ ∧ (_ → _))
  grind only

def Path (R : S α) (G : α → S α) (P : S α) : Prop :=
  P ⊆ R ∧ (∀ i, i ∈ P → ∀ j, j ∈ R → i ∈ G j → j ∈ P) ∧
     ∀ i, i ∈ P → ∀ j, j ∈ P → i ∈ G j ∨ j ∈ G i

def route (R : S α) (G : α → S α) (i : α) : S α :=
  fun j => j ∈ R ∧ i ∈ G j

omit [Ground α] in
theorem mem_route : j ∈ route R G i ↔ j ∈ R ∧ i ∈ G j := Iff.rfl

omit [Ground α] in
theorem Forest.lam (a : Forest R F G) (used : ∀ i, i ∈ R → F i ≠ ∅) :
    Lam R G := by
  rintro i p j q ⟨l,b,c⟩
  obtain ⟨x,t⟩ := nonempty.mp (used _ (a.rows _ p b))
  rcases a.cmp p q ⟨x,a.labels p b t,a.labels q c t⟩ with e|e
  · exact Or.inl (a.down q e)
  exact Or.inr (a.down p e)

omit [Ground α] in
theorem Forest.route (a : Forest R F G) (i : α) (h : F i ≠ ∅)
    : Path R G (route R G i) := by
  refine ⟨fun _ p => p.1,fun _ p _ q s => ⟨q,a.down q s p.2⟩,?_⟩
  intro j p k q
  obtain ⟨x,t⟩ := nonempty.mp h
  exact a.cmp p.1 q.1 ⟨x,a.labels p.1 p.2 t,a.labels q.1 q.2 t⟩

omit [Ground α] in
theorem Forest.scope (a : Forest R F G) (p : i ∈ R) :
    G i ⊆ below R F (F i) := fun _ q => ⟨a.rows _ p q,a.labels p q⟩

theorem Forest.nested (a : Forest R F G) (p : i ∈ R) (q : j ∈ G i) (e : i ≠ j) :
    n (G j) < n (G i) := by
  apply n_lt (a.down p q)
  intro z
  exact e (a.anti p q (by rw [z]; exact a.self i p))

omit [Ground α] in
theorem Forest.separate (a : Forest R F G) (sw : W ⊆ R) (w : Separate W G) :
    Separate W F := by
  intro i p j q k x hi hj
  have b := w p q k
  rcases a.cmp (sw p) (sw q) ⟨x,hi,hj⟩ with e|e
  · exact b (a.self i (sw p)) e
  exact b e (a.self j (sw q))

omit [Ground α] in
theorem Path.up (a : Path R G P) (p : i ∈ P) : route R G i ⊆ P :=
  fun _ s => a.2.1 _ p _ s.1 s.2

omit [Ground α] in
theorem Path.base (R : S α) (G : α → S α) : Path R G ∅ :=
  ⟨empty_sub _,fun _ q => False.elim q,fun _ q => False.elim q⟩

end Depth.Oracle
