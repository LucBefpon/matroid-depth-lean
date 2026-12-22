/-
A level gives one predicted upper bound per branch. The predictions can
be added before seeing the actual decomposition into disjoint marks.
-/
import Credit
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


structure Forecast (α : Type) where
  total : Int
  charge : α → Int
  saved : S α → Int

def Forecast.add (p q : Forecast α) : Forecast α :=
  ⟨p.total + q.total,fun i => p.charge i + q.charge i,fun X => p.saved X + q.saved X⟩

structure Estimate (R : S α) (G : α → S α) (p : Forecast α) : Prop where
  nn : ∀ X, 0 ≤ p.saved X
  mono : ∀ ⦃X Y⦄, X ⊆ Y → p.saved X ≤ p.saved Y
  cuts : ∀ W, W ⊆ R → Separate W G → ∀ X, Disj (joined G W) X →
    tally W p.charge + p.saved X ≤ p.total

def Allocation (N : Mat α) (V U R T : S α) (F G : α → S α) (p : Forecast α) :=
  ∃ J, J ⊆ T ∧ Share N U (T \ J) F ∧ N V - N U = p.total ∧
    ∀ i, i ∈ R → n (G i ∩ J) ≤ p.charge i

variable {p q : Forecast α} {S' : S α} {C' : α → S α}

theorem Estimate.add (v : Estimate R G p) (w : Estimate R G q) :
    Estimate R G (p.add q) := by
  refine ⟨fun X => Int.add_nonneg (v.nn _) (w.nn _),fun _ _ s => Int.add_le_add (v.mono s) (w.mono s),?_⟩
  intro W s u X l
  have := v.cuts W s u X l
  have := w.cuts W s u X l
  simp only [Forecast.add,tally_add]
  omega

theorem Allocation.next (v : Allocation N X U R R F G p)
    (w : ∀ T, T ⊆ R → Share N U T F → Allocation N U V R T F G q) :
    Allocation N X V R R F G (p.add q) := by
  obtain ⟨J,a,h,d,b⟩ := v
  obtain ⟨K,s,g,t,m⟩ := w _ (sub_sd _ _) h
  rw [show (R \ J) \ K = R \ (J ∪ K) by sets] at g
  refine ⟨J ∪ K,by sets,g,by change _ = p.total + q.total; omega,?_⟩
  intro i u
  have r := n_un (G i ∩ J) (G i ∩ K)
  rw [show G i ∩ J ∪ (G i ∩ K) = G i ∩ (J ∪ K) by sets] at r
  exact Int.le_trans r (Int.add_le_add (b i u) (m i u))

open Classical in
noncomputable def prediction (M : Mat α) (I : S α) (C' F G : α → S α)
    (S' P : S α) (score : Int) : Forecast α :=
  ⟨totalCap M I C',fun i => branchCap M I C' S' (F i) (G i),
      fun X => if P ⊆ X then score else 0⟩

theorem prediction.earns (M : Mat α) (I : S α) (C' F G : α → S α)
    (S' P : S α) (score : Int) :
    (prediction M I C' F G S' P score).saved P = score :=
  ite_eq_left (sub_refl _)

theorem prediction.valid (old : Forest R F G)
    (pay : ∀ i, i ∈ I → Pays M (C' i) R F G t S')
    (d0 : 0 ≤ d) (slot : n (S' \ P) + d ≤ n I) :
    Estimate R G (prediction M I C' F G S' P d) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro X
    simp only [prediction]
    split <;> omega
  · intro X Y sub
    simp only [prediction]
    by_cases yes : P ⊆ X
    · rw [ite_eq_left yes,ite_eq_left (sub_trans yes sub)]; omega
    rw [ite_eq_right yes]
    split <;> omega
  intro W s m X miss
  have v := old.separate s m
  simp only [prediction]
  split
  · rename_i u
    have a := branchCap.save (C':=C') (I:=I) (d:=d) v m
      (fun i h => ⟨(pay i h).conn,(pay i h).pos⟩)
      (miss.shrink (sub_refl _) u) (T:=S') (by omega)
    omega
  rw [Int.add_zero]
  exact branchCap.full v M _ _ _ _

theorem Counted.allocation (c : Counted M I C' R F G S' J) (s : J ⊆ T)
    (v : Share N U (T \ J) F) (eq : N V - N U = totalCap M I C') (P : S α) (d : Int) :
    Allocation N V U R T F G (prediction M I C' F G S' P d) := by
  refine ⟨J,s,v,eq,?_⟩
  intro i u
  exact Int.le_trans (c.bound i u) (branchCap.monotone M _ _ (by sets) _ _)

end Depth.Oracle
