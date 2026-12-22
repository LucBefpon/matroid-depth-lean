/-
A constant safe flat on a large group of representatives, and a reserve
with at most c+1 members containing a prescribed representative.
-/
import Positions
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {f : S α → Int} {L' H : S α} {a b : Int}

def groupAt (I : S α) (v : α → Int) (a : Int) : S α := fun i => i ∈ I ∧ v i = a

theorem group_bound {I : S α} {a : Int} (v : α → Int) (lo : a ≤ b+1)
    (within : ∀ i, i ∈ I → a ≤ v i ∧ v i ≤ b)
    (bound : ∀ t, a ≤ t → t ≤ b → n (groupAt I v t) ≤ d) :
    n I ≤ (b-a+1)*d := by
  by_cases e : a ≤ b
  · let J : S α := fun i => i ∈ I ∧ a < v i
    have dj : Disj (groupAt I v a) J := by
      rintro _ ⟨_,s⟩ ⟨_,q⟩
      omega
    have eq : groupAt I v a ∪ J = I := by
      refine sub_anti (un_sub (fun _ m => m.1) (fun _ m => m.1)) ?_
      intro i p
      by_cases q : v i = a
      · exact Or.inl ⟨p,q⟩
      exact Or.inr ⟨p,by have := within _ p; omega⟩
    have le : n J ≤ (b-(a+1)+1)*d := by
      apply group_bound (a:=a+1) v (by omega)
      · rintro _ ⟨i,k⟩
        have := within _ i
        omega
      intro t u w
      exact Int.le_trans (n_mono (show groupAt J v t ⊆ groupAt I v t
        from fun _ z => ⟨z.1.1,z.2⟩)) (bound t (by omega) w)
    have := bound a (Int.le_refl _) e
    rw [← eq,dj.add,show b-a+1 = b-(a+1)+1+1 by omega,Int.add_mul,Int.one_mul]
    omega
  have q : I = ∅ := sub_anti (fun i m => by have := within i m; omega) (empty_sub _)
  rw [q,n_zero,show b-a+1 = 0 by omega,Int.zero_mul]
  omega
termination_by (b-a+1).toNat
decreasing_by omega

theorem group_large (v : α → Int) (lo : a ≤ b)
    (within : ∀ i, i ∈ I → a ≤ v i ∧ v i ≤ b) (size : (b-a+1)*d < n I) :
    ∃ J, J ⊆ I ∧ d < n J ∧ ∀ i, i ∈ J → ∀ j, j ∈ J → v i = v j := by
  apply Classical.byContradiction
  intro bad
  have bnd : n I ≤ (b-a+1)*d := by
    apply group_bound v (by omega) within
    intro z _ _
    apply Int.le_of_not_gt
    intro lt
    exact bad ⟨_,fun _ t => t.1,lt,fun _ t _ u => t.2.trans u.2.symm⟩
  omega

omit [Ground α] in
theorem Flat.same (m : Weight f I) (q : Flat f I P) (s : P ⊆ Q)
    (t : Q ⊆ I) (e : f P = f Q) : P = Q := by
  apply sub_anti s
  intro i u
  apply Classical.byContradiction
  intro bad
  have := q.2 _ (t u) bad
  have := m.mono _ _ (un_sub s (one_sub u)) t
  omega

theorem Weight.filled (m : Weight f I) (s : H ⊆ I) (a : A ⊆ H)
    (flat : ∀ i, i ∈ H → f (A ∪ {i}) = f A) : f A = f H := by
  obtain ⟨D,⟨ad,dh,e⟩,big⟩ := large_set
    (fun U => A ⊆ U ∧ U ⊆ H ∧ f U = f A) A ⟨sub_refl _,a,rfl⟩
  have u : H ⊆ D := by
    intro i p
    apply Classical.byContradiction
    intro no
    have eq : f (D ∪ {i}) = f D := by
      have le := m.mono _ _ (sub_left D {i}) (sub_trans (un_sub dh (one_sub p)) s)
      by_cases g : f D < f (D ∪ {i})
      · have := m.inc _ _ ad (sub_trans dh s) _ (s p) no g
        have := flat _ p
        omega
      omega
    have max := big (D ∪ {i}) ⟨sub_trans ad (sub_left _ _),un_sub dh (one_sub p),eq.trans e⟩
    have w := eq_of_card (sub_left D {i}) max
    exact no (by rw [w]; exact Or.inr rfl)
  exact e.symm.trans (congrArg f (sub_anti dh u))

theorem Weight.reserve (m : Weight f I) (s : H ⊆ I) (p : i ∈ H) :
    ∃ A, i ∈ A ∧ A ⊆ H ∧ f A = f H ∧ n A ≤ 1 + f H - f {i} := by
  obtain ⟨A,⟨iA,a,k⟩,big⟩ := large_set
    (fun A => i ∈ A ∧ A ⊆ H ∧ n A ≤ 1+f A-f {i}) {i}
    ⟨rfl,one_sub p,by rw [n_one]; omega⟩
  have e : f A = f H := by
    apply m.filled s a
    intro j u
    have v := un_sub a (one_sub u)
    have le := m.mono _ _ (sub_left A {j}) (sub_trans v s)
    by_cases b : f A < f (A ∪ {j})
    · have nn := n_un A {j}
      rw [n_one] at nn
      have t := big (A ∪ {j}) ⟨Or.inl iA,v,by omega⟩
      have eq := eq_of_card (sub_left A {j}) t
      exact congrArg f eq.symm
    omega
  exact ⟨A,iA,a,e,by omega⟩


/-- A spanning reserve inside a safe flat. -/
theorem keep_reserve (m : Weight f I) (s : H ⊆ I) (u : j ∈ I)
    (supp : Supports f I H j) (p : i ∈ D) (v : D ⊆ H) :
    ∃ O T, i ∈ O ∧ O ⊆ H ∧ T ⊆ D ∧ Disj O T ∧
      n D ≤ n T + (1 + f H - f {i}) ∧ f ({j} ∪ (O ∪ T)) = f O := by
  obtain ⟨O,a,b,e,k⟩ := m.reserve s (v p)
  have add := supp.gain m s u
  refine ⟨O,D \ O,a,b,sub_sd _ _,(sd_disj _ _).sym,?_,?_⟩
  · have r := n_mono (show D ⊆ (D \ O) ∪ O by sets)
    have := n_un (D \ O) O
    omega
  have lo := m.mono _ _ (show O ⊆ ({j} : S α) ∪ (O ∪ (D \ O)) by sets)
    (show _ ⊆ I by sets)
  have hi := m.mono _ _ (show ({j} : S α) ∪ (O ∪ (D \ O)) ⊆ H ∪ {j} by sets)
    (un_sub s (one_sub u))
  omega

/-- If the flats are nested along a path, grouping by integer rank
is the same as grouping by the flat itself. -/
theorem one_flat (m : Weight f I) {A' : α → S α} (old : Forest R F G)
    (p : Path R G P) (L : S α → S α)
    (quiet : ∀ Q, Path R G Q → Q ⊆ P → Flat f I (L Q))
    (anti : ∀ Q T, Path R G Q → Path R G T → Q ⊆ T → L T ⊆ L Q)
    (lo : a ≤ b)
    (bound : ∀ i, i ∈ H → a ≤ f (L (position F P (A' i))) ∧ f (L (position F P (A' i))) ≤ b)
    (many : (b-a+1)*d < n H) (nn : 0 ≤ d) :
    ∃ D i, D ⊆ H ∧ i ∈ D ∧ d < n D ∧
      ∀ j, j ∈ D → position F P (A' j) ⊆ position F P (A' i) ∧
        L (position F P (A' j)) = L (position F P (A' i)) := by
  obtain ⟨D,s,y,eq⟩ := group_large (fun i => f (L (position F P (A' i)))) lo bound many
  obtain ⟨w,t⟩ := nonempty.mp (show D ≠ ∅ by intro e; rw [e,n_zero] at y; omega)
  obtain ⟨i,k,last⟩ := maximize (fun i => i ∈ D)
    (fun i => n (position F P (A' i))) (n P) (fun _ _ => n_mono (position.sub _ _ _)) _ t
  refine ⟨D,i,s,k,y,?_⟩
  intro j h
  have pi := position.path p old (A' i)
  have pj := position.path p old (A' j)
  have u : position F P (A' j) ⊆ position F P (A' i) := by
    rcases pj.line pi p (position.sub _ _ _) (position.sub _ _ _) with r|r
    · exact r
    rw [eq_of_card r (last _ h)]
    exact sub_refl _
  have e := (quiet _ pi (position.sub _ _ _)).same m (anti _ _ pj pi u)
    (quiet _ pj (position.sub _ _ _)).1 (eq _ k _ h)
  exact ⟨u,e.symm⟩
end Depth.Oracle
