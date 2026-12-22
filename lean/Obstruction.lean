/-
When there is no oversized circuit, lift a small excluded minor to a
bounded restriction. A deletion-minimal obstruction is therefore either
a circuit or bounded as a function of the threshold.
-/
import Universal
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H : Nat}

theorem some_obstruction (bad : ¬ HasTree M E H) :
    ∃ A B, A ⊆ E ∧ B ⊆ E ∧ Disj A B ∧ MinimalMinor (M ／ B) A H := by
  let p : S α → Prop := fun A => A ⊆ E ∧ ∃ B, B ⊆ E ∧ Disj A B ∧ ¬ HasTree (M ／ B) A H
  have init : p E := ⟨sub_refl _,∅,empty_sub _,by sets,by rwa [con_nil]⟩
  obtain ⟨A,⟨s,B,u,dj,no⟩,min⟩ := small_set p E init
  refine ⟨A,B,s,u,dj,no,?_⟩
  intro i m
  have ok : ¬p (A \ {i}) := by
    intro v
    have e := min _ (sub_sd A {i}) v
    have := n_erase m
    rw [e] at this; omega
  constructor
  · exact Classical.byContradiction fun v => ok ⟨by sets,B,u,by sets,v⟩
  · apply Classical.byContradiction
    intro v
    rw [con_con] at v
    exact ok ⟨by sets,B ∪ {i},by sets,by sets,v⟩

theorem fundamental (m : i ∈ A) (dj : Disj A B)
    (b : Basis M B U) (l : Basis (M ／ B) A V) (no : i ∉ V) :
    ∃ W, W ⊆ U ∪ V ∪ {i} ∧ i ∈ W ∧ Circ M W := by
  have u := b.2.1
  have v := l.2.1
  rw [← b.con] at v
  have d : Disj U V := dj.sym.shrink b.1 l.1
  have free := (Indep.pair u d).mp v
  have dep : ¬ Indep M (U ∪ V ∪ {i}) := by
    intro a
    have r := M.mono (show U ∪ V ∪ {i} ⊆ U ∪ A by have := l.1; sets)
    have h : (M ／ U) V = (M ／ U) A := by rw [b.con]; exact l.2.2
    rw [con_r,con_r] at h
    have z : Disj (U ∪ V) {i} := by have := b.1; sets
    unfold Indep at a free
    rw [z.add,n_one] at a
    omega
  obtain ⟨W,f,c⟩ := exists_circ dep
  exact ⟨W,f,Classical.byContradiction (fun h => c.dep (free.sub (by sets))),c⟩

theorem preserve_minor (a : A ⊆ E) (s : B ⊆ E) (dj : Disj A B)
    (cap : Cap M E d) (pos : 1 ≤ d) :
    ∃ U, U ⊆ B ∧ n U ≤ n A * (d-1) ∧ EqOn (M ／ U) (M ／ B) A := by
  obtain ⟨K,k⟩ := basis M B
  obtain ⟨V,l⟩ := basis (M ／ B) A
  have aux : ∀ i, ∃ W, i ∈ A \ V → W ⊆ K ∪ V ∪ {i} ∧ i ∈ W ∧ Circ M W := by
    intro i
    by_cases h : i ∈ A \ V
    · obtain ⟨W,p⟩ := fundamental h.1 dj k l h.2
      exact ⟨W,fun _ => p⟩
    · exact ⟨∅,fun m => False.elim (h m)⟩
  let W := fun i => Classical.choose (aux i)
  have prop : ∀ i, i ∈ A \ V → W i ⊆ K ∪ V ∪ {i} ∧ i ∈ W i ∧ Circ M (W i) :=
    fun i => Classical.choose_spec (aux i)
  let F := fun i => W i \ {i}
  let U := joined F (A \ V) ∩ K
  have inc : U ⊆ B := fun _ h => k.1 h.2
  have count : n U ≤ n A * (d - 1) := by
    have lim : ∀ i, i ∈ A \ V → n (F i) ≤ d-1 := by
      intro i m
      obtain ⟨e,h,c⟩ := prop i m
      have le := cap (show W i ⊆ E by have := k.1; have := l.1; sets) c
      unfold F; rw [n_erase h]; omega
    have q := n_mono (show U ⊆ joined F (A \ V) by unfold U; sets)
    have := join_size F (d-1) lim
    have := Int.mul_le_mul_of_nonneg_right (n_mono (sub_sd A V)) (show 0 ≤ d-1 by omega)
    omega
  have spans : ∀ i, i ∈ A → M ((U ∪ V) ∪ {i}) = M (U ∪ V) := by
    intro i h
    by_cases v : i ∈ V
    · rw [un_of_sub' (show ({i} : S α) ⊆ U ∪ V by sets)]
    have m : i ∈ A \ V := ⟨h,v⟩
    obtain ⟨e,t,c⟩ := prop i m
    have inside : W i \ {i} ⊆ U ∪ V := by
      intro x p
      by_cases y : x ∈ V
      · exact Or.inr y
      · have j : x ∈ joined F (A \ V) := ⟨i,m,p⟩
        exact Or.inl ⟨j,show x ∈ K by sets⟩
    exact M.span_mono inside (by rw [split_one t,c.span t])
  have all : M (U ∪ V ∪ A) = M (U ∪ V) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨X,⟨x,q⟩,max⟩ := large_set (fun X => X ⊆ A ∧ M (U ∪ V ∪ X) = M (U ∪ V))
      ∅ ⟨empty_sub _,by rw [un_empty]⟩
    have ne : A ≠ X := by intro e; rw [← e] at q; contradiction
    obtain ⟨i,m,no⟩ := not_sub (show ¬A ⊆ X from fun g => ne (sub_anti g x))
    have g := M.span_mono (sub_left (U ∪ V) X) (spans i m)
    have b := max (X ∪ {i}) ⟨by sets,by rw [← un_assoc,g,q]⟩
    have e := eq_of_card (sub_left X {i}) b
    exact no (e.symm ▸ (show i ∈ X ∪ {i} from Or.inr rfl))
  rw [un_assoc,un_of_sub l.1] at all
  have e : (M ／ U) A = (M ／ B) A := by
    have b := con_anti M inc A
    have u := (M ／ U).card V
    have q := l.size
    rw [con_r,con_r] at b
    rw [con_r] at u q
    rw [con_r,con_r]
    omega
  exact ⟨U,inc,count,Ht.eqOn_of_rank inc e⟩

theorem restriction_witness (bad : ¬HasTree M E H) :
    (∃ C, C ⊆ E ∧ Circ M C ∧ (2 : Int)^H < n C) ∨
    ∃ X, X ⊆ E ∧ n X ≤ (2 : Int)^H * wholeBound (H+1) ∧ ¬HasTree M X H := by
  by_cases c : ∃ C, C ⊆ E ∧ Circ M C ∧ (2 : Int)^H < n C
  · exact Or.inl c
  have cap : Cap M E ((2 : Int)^H) :=
    fun C a b => Int.le_of_not_gt (fun g => c ⟨C,a,b,g⟩)
  obtain ⟨A,B,a,b,dj,no⟩ := some_obstruction bad
  have le := (short_obstruction no).2
  have pos : 1 ≤ (2 : Int)^H := by have := pow_two_bigger H; omega
  obtain ⟨U,s,small,eq⟩ := preserve_minor a b dj cap pos
  right
  refine ⟨A ∪ U,by sets,?_,?_⟩
  · have bound := Int.mul_le_mul_of_nonneg_left le (show 0 ≤ (2 : Int)^H by omega)
    have := n_un A U
    rw [Int.mul_sub,Int.mul_one,Int.mul_comm] at small
    omega
  · intro tr
    have q := tr.contract (sub_right A U)
    rw [show (A ∪ U) \ U = A by sets] at q
    exact no.1 (q.eqOn eq)

theorem minimal_restriction (bad : ¬HasTree M E H)
    (min : ∀ X, X ⊆ E → X ≠ E → HasTree M X H) :
    Circ M E ∨ n E ≤ (2 : Int)^H * wholeBound (H+1) := by
  rcases restriction_witness bad with ⟨C,s,c,z⟩|⟨X,s,u,p⟩
  · by_cases e : C = E
    · exact Or.inl (e ▸ c)
    · have := circuit_bound (min C s e) (sub_refl C) c
      omega
  · have eq : X = E := Classical.byContradiction (fun ne => p (min X s ne))
    exact Or.inr (eq ▸ u)

end Depth.Oracle
