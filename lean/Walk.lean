/-
Comparable paths, the last common vertex of label paths, and the
forced cost of a prefix. The empty path denotes the dummy root.
-/
import Border
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


def cone (V : S α) (F : α → S α) (P : S α) : S α :=
  fun x => x ∈ V ∧ ∀ i, i ∈ P → x ∈ F i

omit [Ground α] in
theorem cone.le (v : i ∈ P) : cone V F P ⊆ F i := fun _ h => h.2 _ v

omit [Ground α] in
theorem cone.anti (s : P ⊆ Q) : cone V F Q ⊆ cone V F P :=
  fun _ v => ⟨v.1,fun _ t => v.2 _ (s t)⟩

omit [Ground α] in
theorem Path.dichotomy (p : Path R G P) (a : Forest R F G)
    (fit : F i ⊆ V) (s : i ∈ R) (no : i ∉ P) :
    F i ⊆ cone V F P ∨ Disj (F i) (cone V F P) := by
  by_cases z : Hit (F i) (cone V F P)
  · obtain ⟨x,k,h⟩ := z
    left
    intro y t
    refine ⟨fit t,?_⟩
    intro j q
    rcases a.cmp s (p.1 q) ⟨x,k,h.2 j q⟩ with b|b
    · exact a.labels (p.1 q) b t
    exact False.elim (no (p.2.1 _ q _ s b))
  right; sets

omit [Ground α] in
theorem Path.fork (a : Forest R F G) (p : Path R G P) (q : Path R G Q)
    (u : ¬P ⊆ Q) (v : ¬Q ⊆ P) : Disj (cone V F P) (cone V F Q) := by
  obtain ⟨i,m,s⟩ := not_sub u
  obtain ⟨j,n,t⟩ := not_sub v
  intro x h k
  rcases a.cmp (p.1 m) (q.1 n) ⟨x,h.2 i m,k.2 j n⟩ with e|e
  · exact t (p.2.1 _ m _ (q.1 n) e)
  exact s (q.2.1 _ n _ (p.1 m) e)

omit [Ground α] in
theorem Path.line (p : Path R G P) (q : Path R G Q) (r : Path R G T)
    (s : P ⊆ T) (u : Q ⊆ T) : P ⊆ Q ∨ Q ⊆ P := by
  by_cases e : P ⊆ Q
  · exact Or.inl e
  obtain ⟨i,h,m⟩ := not_sub e
  right
  intro j v
  rcases r.2.2 _ (s h) _ (u v) with b|b
  · exact p.2.1 _ h _ (q.1 v) b
  exact False.elim (m (q.2.1 _ v _ (p.1 h) b))

omit [Ground α] in
theorem Path.prior (p : Path R G P) (q : Path R G Q) (s : P ⊆ Q)
    (z : i ∈ Q) (h : i ∉ P) : P ⊆ Q \ G i := by
  intro j v
  exact ⟨s v,fun b => h (p.2.1 _ v _ (q.1 z) b)⟩

omit [Ground α] in
theorem Path.prev (q : Path R G Q) (a : Forest R F G) (z : i ∈ Q) :
    Path R G (Q \ G i) := by
  refine ⟨sub_trans (sub_sd _ _) q.1,?_,fun i s j t => q.2.2 i s.1 j t.1⟩
  intro j v k t u
  exact ⟨q.2.1 _ v.1 _ t u,fun b => v.2 (a.down (q.1 z) b u)⟩

omit [Ground α] in
theorem Path.route_eq (q : Path R G Q) (a : Forest R F G) (z : i ∈ Q) :
    route R G i = (Q \ G i) ∪ {i} := by
  apply s_ext.mpr
  intro j
  constructor
  · intro k
    by_cases e : j = i
    · exact Or.inr e
    exact Or.inl ⟨q.up z k,fun v => e (a.anti k.1 k.2 v)⟩
  rintro (⟨h,m⟩|h)
  · exact ⟨q.1 h,(q.2.2 _ z _ h).resolve_right m⟩
  rw [mem_one.mp h]
  exact ⟨q.1 z,a.self _ (q.1 z)⟩

theorem Path.length (q : Path R G Q) (a : Forest R F G) (z : i ∈ Q) :
    n (route R G i) = n (Q \ G i) + 1 := by
  have dj : Disj (Q \ G i) {i} := by have := a.self i (q.1 z); sets
  rw [q.route_eq a z,dj.add,n_one]

theorem Path.tip (q : Path R G Q) (a : Forest R F G) (ne : Q ≠ ∅) :
    ∃ i, i ∈ Q ∧ route R G i = Q := by
  obtain ⟨j,v⟩ := nonempty.mp ne
  obtain ⟨i,h,b⟩ := minimize (fun i => i ∈ Q) (fun i => n (G i))
    0 (fun _ _ => n_nonneg _) _ v
  refine ⟨i,h,sub_anti (q.up h) ?_⟩
  intro k t
  refine ⟨q.1 t,?_⟩
  by_cases e : i = k
  · rw [e]; exact a.self _ (q.1 t)
  rcases q.2.2 _ h _ t with u|u
  · exact u
  have := b k t
  have := a.nested (q.1 h) u e
  omega

theorem Path.initial {Q : S α} (q : Path R G Q) (a : Forest R F G)
    (low : 0 ≤ d) (high : d ≤ n Q) :
    ∃ P, Path R G P ∧ P ⊆ Q ∧ n P = d := by
  by_cases eq : d = n Q
  · exact ⟨Q,q,sub_refl _,eq.symm⟩
  have ne : Q ≠ ∅ := by intro h; rw [h,n_zero] at eq high; omega
  obtain ⟨i,h,b⟩ := q.tip a ne
  have le := q.length a h
  rw [b] at le
  obtain ⟨P,p,s,t⟩ := (q.prev a h).initial a low (by omega)
  exact ⟨P,p,sub_trans s (sub_sd _ _),t⟩
termination_by (n Q).toNat
decreasing_by
  have := n_lt (sub_sd Q (G i)) (by
    intro e
    exact (show i ∈ Q \ G i by rwa [e]).2 (a.self _ (q.1 h)))
  have := n_nonneg (Q \ G i)
  omega

theorem Path.forced (q : Path R G Q) (a : Forest R F G) (low : 0 ≤ d) :
    ∃ A, A ⊆ Q ∧ n (Q \ A) ≤ d ∧ n A = max 0 (n Q-d) ∧
      ∀ i, i ∈ Q → n (A \ G i) = max 0 (n (Q \ G i)-d) := by
  obtain ⟨P,p,s,t⟩ := q.initial a (d:=min (n Q) d)
    (by have := n_nonneg Q; omega) (by omega)
  refine ⟨Q \ P,sub_sd _ _,?_,?_,?_⟩
  · rw [show Q \ (Q \ P) = P by sets]; omega
  · rw [n_sd s]; omega
  intro i m
  by_cases e : i ∈ P
  · have v : Q \ G i ⊆ P := by
      intro j b
      exact p.2.1 i e j (q.1 b.1) ((q.2.2 _ m _ b.1).resolve_right b.2)
    have := n_mono v
    rw [show (Q \ P) \ G i = ∅ by sets,n_zero]
    omega
  have u := p.prior q s m e
  rw [show (Q \ P) \ G i = (Q \ G i) \ P by sets,n_sd u]
  have := n_mono (sub_sd Q (G i))
  have := n_mono u
  omega

end Depth.Oracle
