/-
At the last oversized side, the union of the unmarked components
is too large for all of them to be selected. The bound on each
individual private problem is known before its optimum is found.
-/
import Locate
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H g l a b k : Nat}

structure Unmarked (M : Mat α) (X A U : S α) : Prop where
  summand : Summ M X U
  free : Disj A U
  all : ∀ Y, Comp M X Y → Disj A Y → Y ⊆ U

theorem Unmarked.unique (p : Unmarked M X A U) (q : Unmarked M X A V) : U ⊆ V := by
  intro x u
  obtain ⟨Y,v,c⟩ := exists_comp M (p.summand.1 u)
  have y := c.inside p.summand ⟨x,v,u⟩
  exact q.all Y c (p.free.shrink (sub_refl _) y) v

theorem peel_marked {X : S α} {d : Int} (nn : 0 ≤ d)
    (per : ∀ C, Comp M X C → n C ≤ (1+n (C ∩ A))*d) :
    ∃ U, Unmarked M X A U ∧ n X ≤ n U + (2*n (X ∩ A))*d := by
  by_cases no : Disj A X
  · refine ⟨X,⟨Components.summ_self _ _,no,fun _ c _ => c.1.1⟩,?_⟩
    rw [no.sym.inter,n_zero,Int.mul_zero,Int.zero_mul,Int.add_zero]
    omega
  obtain ⟨x,hx,ax⟩ : Hit X A := by sets
  obtain ⟨Y,m,q⟩ := exists_comp M hx
  have other := Ht.summ_sd q.1
  have y := q.1.1
  obtain ⟨U,p,r⟩ := peel_marked (X := X \ Y) nn
    (fun Z z => per Z ⟨Ht.summ_trans other z.1,z.2⟩)
  refine ⟨U,⟨Ht.summ_trans other p.summand,p.free,?_⟩,?_⟩
  · intro Z z free
    have ne : Z ≠ Y := by intro e; rw [e] at free; exact free ax m
    have dis := z.disj q ne
    have t := z.1.1
    have u : Z ⊆ X \ Y := by sets
    exact p.all Z ⟨⟨u,z.1.2.sub (sub_refl _) (by sets)⟩,z.2⟩ free
  · have cost := per Y q
    have pos := n_pos (nonempty_of (show x ∈ Y ∩ A from ⟨m,ax⟩))
    have a : n ((X \ Y) ∩ A) = n (X ∩ A) - n (Y ∩ A) := by
      rw [show (X \ Y) ∩ A = (X ∩ A) \ (Y ∩ A) by sets,n_sd (by sets)]
    have add := Int.mul_le_mul_of_nonneg_right
      (show 2*n ((X \ Y) ∩ A) + (1 + n (Y ∩ A)) ≤ 2*n (X ∩ A) by omega) nn
    rw [Int.add_mul] at add
    rw [n_sd y] at r
    omega
termination_by (n X).toNat
decreasing_by have := n_lt other.1 (by sets); have := n_nonneg (X \ Y); omega


theorem Oversize.unmarked (o : Oversize M E A H X g)
    (per : ∀ Y, Comp (M ／ (E \ X)) X Y → Fits M E A H g Y) :
    ∃ U, Unmarked (M ／ (E \ X)) X A U ∧
      quota H * loadBound H g (edgeCost M E X).toNat < n U := by
  let b := (edgeCost M E X).toNat
  have z := load_pos H g b
  have per' : ∀ C, Comp (M ／ (E \ X)) X C →
      n C ≤ (1+n (C ∩ A))*loadBound H g b := by
    intro C w
    have sub := summ_cost o.sub w.1
    have le := load_mono H g (show (edgeCost M E C).toNat ≤ b by unfold b; omega)
    exact Int.le_trans (per C w) (Int.mul_le_mul_of_nonneg_left le
      (by have := n_nonneg (C ∩ A); omega))
  obtain ⟨U,p,s⟩ := peel_marked (Int.le_of_lt z) per'
  have a := quota_min H
  have j := n_nonneg (X ∩ A)
  have le := Int.mul_le_mul_of_nonneg_right
    (show quota H + 2*n (X ∩ A) ≤ (1+n (X ∩ A))*quota H by
      have := Int.mul_le_mul_of_nonneg_left a j
      rw [Int.add_mul,Int.one_mul]; omega)
    (Int.le_of_lt z)
  rw [Int.add_mul,Int.mul_assoc (1+n (X ∩ A))] at le
  refine ⟨U,p,?_⟩
  have big := o.big
  unfold b at *
  omega


variable {F : α → S α}

structure SmallFamily (M : Mat α) (E A : S α) (H : Nat)
    (B I : S α) (F : α → S α) (g b : Nat) : Prop where
  parts : Parts M E B I F
  base : A ⊆ B
  cover : joined F I = E \ B
  pay : g+b ≤ H
  width : excess M B F I ≤ (b : Int)
  light : Light F I (excess M B F) (rate H^g)
  large : quota H * loadBound H g b < n (joined F I)

theorem Oversize.candidates (o : Oversize M E A H X g) (s : A ⊆ E)
    (per : ∀ Y, Comp (M ／ (E \ X)) X Y → Fits M E A H g Y) :
    ∃ U I F, Unmarked (M ／ (E \ X)) X A U ∧
      SmallFamily M E A H (E \ U) I F g (edgeCost M E X).toNat := by
  obtain ⟨U,v,big⟩ := o.unmarked per
  have p := v.summand
  have u := sub_trans p.1 o.sub
  have e : E \ (E \ U) = U := by sets
  obtain ⟨I,F,fam,cov⟩ := component_list M (sub_sd E U)
  refine ⟨U,I,F,v,fam,by have := v.free; sets,cov,?_,?_,?_,?_⟩
  · have := o.width
    have := edgeCost_nn M E X
    omega
  · rw [e] at cov
    unfold excess
    rw [cov]
    have t := summ_cost o.sub p
    unfold edgeCost at *
    omega
  · intro i m k hj
    have c := fam.comp i m
    rw [e] at c
    have y := c.1.1
    have no : F i ∩ A = ∅ := by have := v.free; sets
    have q := comp_eqOn c (summ_side o.sub p)
    have r := per (F i) ⟨Ht.summ_trans p q.1,q.2⟩
    unfold Fits at r
    rw [no,n_zero,Int.add_zero,Int.one_mul] at r
    have val : edgeCost M E (F i) = excess M (E \ U) F {i} := by
      unfold edgeCost excess
      rw [join_single,summ_side u c.1 (sub_refl _)]
    exact Int.le_trans r (load_mono H g (show (edgeCost M E (F i)).toNat ≤ k by omega))
  · rwa [cov,e]

theorem SmallFamily.private_size (a : SmallFamily M E A H B I F g b)
    (m : i ∈ I) : n (F i) ≤ rate H^H := by
  have w := a.parts.weight.mono _ _ (one_sub m) (sub_refl _)
  exact Int.le_trans (a.light i m b (Int.le_trans w a.width)) (load_bounded a.pay)

theorem locate_small (tr : HasTree M E H) (s : A ⊆ E)
    (huge : (1+n A)*wholeBound H < n E) :
    ∃ B I F g b, SmallFamily M E A H B I F g b := by
  obtain ⟨X,g,_,o,p⟩ := (Oversize.root tr s huge).locate
  obtain ⟨U,I,F,_,v⟩ := o.candidates s p
  exact ⟨_,I,F,_,_,v⟩

end Depth.Oracle
