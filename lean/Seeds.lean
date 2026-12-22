/-
Short witnesses for a split found from an arbitrary prescribed basis.
-/
import Partial
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H : Nat}

def Cyclic (M : Mat α) (X : S α) := ∀ i, i ∈ X → M (X \ {i}) = M X

theorem fund_family (b : Basis M E D) :
    ∃ F : α → S α, ∀ i, i ∈ E \ D → Fund M D i (F i) := by
  have yes : ∀ i, ∃ C, i ∈ E \ D → Fund M D i C := by
    intro i
    by_cases h : i ∈ E \ D
    · obtain ⟨C,c⟩ := fund_exists b h.1 h.2
      exact ⟨C,fun _ => c⟩
    · exact ⟨∅,fun p => False.elim (h p)⟩
  exact ⟨fun i => Classical.choose (yes i),fun i => Classical.choose_spec (yes i)⟩

theorem fund_union (b : Basis M E D) (f : ∀ i, i ∈ E \ D → Fund M D i (F i))
    (a : P ⊆ E \ D) :
    let U := joined F P
    U ⊆ E ∧ U \ D = P ∧ Basis M U (D ∩ U) ∧ Cyclic M U := by
  let U := joined F P
  have cover : U ⊆ D ∪ P := by
    intro x m
    obtain ⟨i,w,v⟩ := mem_join.mp m
    have z := (f i (a w)).sub v
    sets
  have u : U ⊆ E := by have := b.1; sets
  have e : P ⊆ U := fun i x => ⟨i,x,(f i (a x)).mem⟩
  refine ⟨u,show U \ D = P by sets,⟨show D ∩ U ⊆ U by sets,
    b.2.1.sub (by sets),?_⟩,?_⟩
  · symm
    apply covered_by
    · sets
    intro i m
    by_cases q : i ∈ D
    · rw [un_of_sub' (one_sub (show i ∈ D ∩ U from ⟨q,m⟩))]
    have p : i ∈ P := (mem_un.mp (cover m)).resolve_left q
    have h := f i (a p)
    have inside : F i ⊆ U := fun _ v => ⟨i,p,v⟩
    have le : F i \ {i} ⊆ D ∩ U := by have := h.sub; sets
    exact M.span_mono le (by rw [split_one h.mem,h.circ.span h.mem])
  · intro x m
    obtain ⟨i,p,v⟩ := mem_join.mp m
    have c := (f i (a p)).circ
    have inside : F i ⊆ U := fun _ q => ⟨i,p,q⟩
    have le : F i \ {x} ⊆ U \ {x} := by sets
    have eq := M.span_mono (t := {x}) le (by rw [split_one v,c.span v])
    rw [split_one (show x ∈ U from m)] at eq
    exact eq.symm

theorem cyclic_size (tr : HasTree M E H) (c : Cyclic M E) :
    n E ≤ (n E - M E) * (2 : Int)^H := by
  obtain ⟨D,b⟩ := basis M E
  obtain ⟨F,f⟩ := fund_family b
  obtain ⟨u,eq,b',_⟩ := fund_union b f (sub_refl (E \ D))
  have le := join_size F ((2 : Int)^H) (I := E \ D) (fun i m =>
    circuit_bound tr (show F i ⊆ E from sub_trans (f i m).sub (un_sub b.1 (one_sub m.1)))
      (f i m).circ)
  have full : E ⊆ joined F (E \ D) := by
    intro x m
    apply Classical.byContradiction
    intro no
    have dt : x ∈ D := by sets
    have ct := c x m
    have split : E \ {x} = joined F (E \ D) ∪ ((D \ {x}) \ joined F (E \ D)) :=
      by have := b.1; sets
    have r := M.subadd (joined F (E \ D)) ((D \ {x}) \ joined F (E \ D))
    rw [← split,ct] at r
    have bound := M.card ((D \ {x}) \ joined F (E \ D))
    have a := n_add (D \ {x}) (joined F (E \ D))
    have q := (sd_disj (D \ {x}) (joined F (E \ D))).add
    rw [un_comm,← split,n_erase m] at q
    have := b.size
    have := b'.size
    rw [n_erase dt,show (D \ {x}) ∩ joined F (E \ D) = D ∩ joined F (E \ D) by sets,
        show (D \ {x}) ∪ joined F (E \ D) = E \ {x} by have := b.1; sets,n_erase m] at a
    omega
  rw [n_sd b.1,b.size] at le
  exact Int.le_trans (n_mono full) le


theorem cyclic_side (cy : Cyclic M U) (s : U ⊆ A ∪ B) :
    Cyclic (M ／ B) (U ∩ A) := by
  intro i m
  have a : i ∈ U := m.1
  have c := cy i a
  have p : U \ {i} ⊆ B ∪ ((U ∩ A) \ {i}) := by sets
  have up := M.span_mono (t := {i}) p (by rw [split_one a,c])
  rw [un_assoc,split_one m] at up
  rw [con_r,con_r,up]

theorem Tight.nullity (c : Tight M P Q A B) (ind : Indep M P) :
    n P - (M ／ B) P = connect M A B := by
  have l := connect_expand M (sub_refl P) c.ri
  have u := connect_expand M c.le (sub_refl B)
  have eq := c.cost
  unfold connect at *
  rw [con_r,un_comm B P]
  unfold Indep at ind
  omega

theorem add_sides (b : Basis M (A ∪ B) D) (dis : Disj A B) :
    ∃ I, D ⊆ I ∧ I ⊆ A ∪ B ∧ Indep M (I ∩ A) ∧ Indep M (I ∩ B) ∧
      n (I \ D) = connect M A B := by
  obtain ⟨P,l,p⟩ := extends_basis (show D ∩ A ⊆ A by sets) (b.2.1.sub (by sets))
  obtain ⟨Q,r,q⟩ := extends_basis (show D ∩ B ⊆ B by sets) (b.2.1.sub (by sets))
  have p' := p.1
  have q' := q.1
  have inD := b.1
  have d : D ⊆ P ∪ Q := by sets
  refine ⟨P ∪ Q,d,by sets,p.2.1.sub (by sets),q.2.1.sub (by sets),?_⟩
  unfold connect
  rw [n_sd d,(dis.shrink p' q').add,p.size,q.size,b.size]

/-- A successful split is represented by just k fundamental circuits.
Both sides of their union have at most k times 2^H labels when H
bounds the two remaining depths. -/
theorem split_seed (b : Basis M (A ∪ B) D) (dis : Disj A B)
    (f : ∀ i, i ∈ (A ∪ B) \ D → Fund M D i (F i))
    (ta : HasTree (M ／ B) A H) (tb : HasTree (M ／ A) B H) :
    ∃ P, P ⊆ (A ∪ B) \ D ∧ n P = connect M A B ∧
      let U := joined F P
      U ⊆ A ∪ B ∧ Indep M (U ∩ A) ∧ Indep M (U ∩ B) ∧
      Tight M (U ∩ A) (U ∩ B) A B ∧
      n (U ∩ A) ≤ n P * (2 : Int)^H ∧ n (U ∩ B) ≤ n P * (2 : Int)^H := by
  obtain ⟨I,i,y,a,q,card⟩ := add_sides b dis
  let P := I \ D
  let U := joined F P
  have s : P ⊆ (A ∪ B) \ D := by unfold P; sets
  obtain ⟨inc,eq,du,cy⟩ := fund_union b f s
  have sub : U ⊆ I := by
    have r : U \ D = I \ D := eq
    sets
  have l : Indep M (U ∩ A) := a.sub (by sets)
  have r : Indep M (U ∩ B) := q.sub (by sets)
  have f1 : n (U \ D) = connect M A B := eq ▸ card
  have ins : U ⊆ A ∪ B := inc
  have t : Tight M (U ∩ A) (U ∩ B) A B := by
    refine ⟨by sets,by sets,?_⟩
    have ul := n_add (U ∩ A) (U ∩ B)
    have dd : Disj (U ∩ A) (U ∩ B) := by sets
    have eu : (U ∩ A) ∪ (U ∩ B) = U := by sets
    have split := (sd_disj U D).shrink (sub_refl _) (show D ∩ U ⊆ D by sets)
    have ad := split.add
    rw [show U \ D ∪ D ∩ U = U by sets] at ad
    have cnt : n (D ∩ U) = M U := du.size
    rw [eu,dd.inter,n_zero] at ul
    unfold connect at f1 ⊢
    rw [eu,l,r]
    omega
  have x := cyclic_size (ta.restrict (show U ∩ A ⊆ A by sets)) (cyclic_side cy ins)
  have y' := cyclic_size (tb.restrict (show U ∩ B ⊆ B by sets))
    (cyclic_side cy (show U ⊆ B ∪ A by sets))
  have cnt : n P = connect M A B := card
  rw [t.nullity l,← cnt] at x
  rw [t.symm.nullity r,connect_symm M B A,← cnt] at y'
  exact ⟨P,s,card,inc,l,r,t,x,y'⟩

end Depth.Oracle
