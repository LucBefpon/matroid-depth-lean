/-
A laminar erasure test. We take a largest set of survivors satisfying
the upper quotas. A disjoint cover by saturated branches certifies its
size. This formulation also permits negative uncapped survivor quotas.
-/
import Room
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {c : α → Int}

def Separate (W : S α) (G : α → S α) :=
  ∀ ⦃i⦄, i ∈ W → ∀ ⦃j⦄, j ∈ W → i ≠ j → Disj (G i) (G j)

omit [Ground α] in
theorem Separate.sub (a : Separate W G) (u : I ⊆ W) : Separate I G :=
  fun _ p _ q => a (u p) (u q)

omit [Ground α] in
theorem Separate.rest (a : Separate W G) (s : i ∈ W) : Disj (G i) (joined G (W \ {i})) := by
  rintro y b ⟨j,⟨v,m⟩,c⟩
  exact a v s m c b

omit [Ground α] in
theorem join_cover (s : ∀ i, i ∈ W → G i ⊆ U) : joined G W ⊆ U := by
  rintro x ⟨i,q,y⟩
  exact s _ q y

omit [Ground α] in
theorem in_union (G : α → S α) (s : i ∈ W) : G i ⊆ joined G W :=
  fun _ p => ⟨i,s,p⟩

theorem Lam.separate {R : S α} (l : Lam R G) :
    ∃ W, W ⊆ R ∧ Separate W G ∧ joined G W = joined G R := by
  by_cases e : R = ∅
  · subst R
    exact ⟨∅,sub_refl _,fun _ p => False.elim p,rfl⟩
  obtain ⟨i,h,k⟩ := maximal_row G e
  let X := R \ below R G (G i)
  have u : X ⊆ R := sub_sd _ _
  have ni : i ∉ X := fun p => p.2 ⟨h,sub_refl _⟩
  have dj : ∀ j, j ∈ X → Disj (G i) (G j) := by
    intro j a y p q
    rcases l h (u a) ⟨y,p,q⟩ with b|b
    · exact a.2 ⟨u a,k _ (u a) b⟩
    exact a.2 ⟨u a,b⟩
  obtain ⟨W,sub,sep,eq⟩ := Lam.separate (l.sub u)
  refine ⟨W ∪ {i},un_sub (sub_trans sub u) (one_sub h),?_,?_⟩
  · rintro j (a|a) z (b|b) diff
    · exact sep a b diff
    · rw [mem_one.mp b]; exact (dj _ (sub a)).sym
    · rw [mem_one.mp a]; exact dj _ (sub b)
    · exact False.elim (diff ((mem_one.mp a).trans (mem_one.mp b).symm))
  rw [join_insert,eq]
  refine sub_anti (un_sub (join_sub G u) (in_union _ h)) ?_
  intro x t
  obtain ⟨j,b,g⟩ := mem_join.mp t
  by_cases p : G j ⊆ G i
  · exact Or.inr (p g)
  exact Or.inl ⟨j,⟨b,fun s => p s.2⟩,g⟩
termination_by (n R).toNat
decreasing_by
  have lt := n_lt u (by intro t; apply ni; rwa [t])
  have := n_nonneg X
  change (n X).toNat < (n R).toNat
  omega

/-- The hypothesis bounds the erased elements in disjoint tight sets
plus the forced elements outside them. It is enough to test tight sets. -/
theorem thin (l : Lam R G)
    (bd : ∀ Y, Y ⊆ R \ A → ∀ W, W ⊆ R → Separate W G →
      (∀ i, i ∈ W → c i ≤ n (G i ∩ Y)) →
      n (joined G W \ Y) + n (A \ joined G W) ≤ d) (high : d ≤ n R) :
    ∃ P, P ⊆ R \ A ∧ n P = n R - d ∧ ∀ i, i ∈ R → n (G i ∩ P) ≤ max 0 (c i) := by
  let ok (Y : S α) := Y ⊆ R \ A ∧ ∀ i, i ∈ R → n (G i ∩ Y) ≤ max 0 (c i)
  have emp : ok ∅ := by
    refine ⟨empty_sub _,?_⟩
    intro i _
    rw [show G i ∩ ∅ = ∅ by sets,n_zero]; omega
  obtain ⟨Y,⟨sub,yes⟩,best⟩ := large_set ok ∅ emp
  let I : S α := fun i => i ∈ R ∧ c i ≤ n (G i ∩ Y)
  have ir : I ⊆ R := fun _ p => p.1
  have all : R \ Y ⊆ joined G I ∪ A := by
    intro x z
    by_cases m : x ∈ A
    · exact Or.inr m
    left
    apply Classical.byContradiction
    intro bad
    have v : ok (Y ∪ {x}) := by
      refine ⟨un_sub sub (one_sub ⟨z.1,m⟩),?_⟩
      intro i a
      by_cases h : x ∈ G i
      · have lt : n (G i ∩ Y) < c i := Int.lt_of_not_ge (fun p => bad ⟨i,⟨a,p⟩,h⟩)
        have le := n_un (G i ∩ Y) {x}
        rw [n_one] at le
        rw [show G i ∩ (Y ∪ {x}) = (G i ∩ Y) ∪ {x} by sets]
        omega
      rw [show G i ∩ (Y ∪ {x}) = G i ∩ Y by sets]
      exact yes _ a
    have more := best _ v
    have t := n_lt (sub_left Y {x}) (by
      intro eq
      exact z.2 ((show Y ∪ {x} ⊆ Y by rw [← eq]; exact sub_refl _) (Or.inr rfl)))
    omega
  obtain ⟨W,u,sep,eq⟩ := (l.sub ir).separate
  have q := bd Y sub W (sub_trans u ir) sep (fun _ p => (u p).2)
  rw [eq] at q
  have cover : R \ Y ⊆ (joined G I \ Y) ∪ (A \ joined G I) := by sets
  have v := Int.le_trans (n_mono cover) (n_un _ _)
  rw [n_sd (sub_trans sub (sub_sd _ _))] at v
  obtain ⟨P,s,e⟩ := subset_size Y (n R-d) (by omega) (by omega)
  refine ⟨P,sub_trans s sub,e,?_⟩
  intro i a
  exact Int.le_trans (n_mono (show G i ∩ P ⊆ G i ∩ Y by sets)) (yes i a)

end Depth.Oracle
