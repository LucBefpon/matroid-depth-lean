/-
Layering within one class of equal singleton excess. The size of each
layer is controlled by the difference from the upper rank bound.
-/
import UnionSide
import CircuitCount
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {a b c r s p q : Int} {f : S α → Int} {Dg ℓ : α → Int}


theorem slice_size (m : Weight f I) (u : Essential f I R) (s : R ⊆ I)
    (lo : ∀ i, i ∈ R → a ≤ f {i}) (k : Nat)
    (v : X ⊆ R) (bound : f X < a+(k : Int)) : n X ≤ binarySize k := by
  induction k generalizing X with
  | _ =>
    by_cases ne : X = ∅
    · rw [ne,n_zero]; exact binary_nn _
    obtain ⟨i,hi,P,Q,p,q,sub,no⟩ := u X v ne
    have less : ∀ W, Flat f I W → i ∉ W → f (X ∩ W) < f X := by
      intro W w h
      have := m.inc (X ∩ W) W (by sets) w.1 i (s (v hi)) h (w.2 i (s (v hi)) h)
      have := m.mono _ _ (show (X ∩ W) ∪ {i} ⊆ X by sets) (sub_trans v s)
      omega
    have l := less P p (by sets)
    have r := less Q q (by sets)
    have := Int.le_trans (lo i (v hi)) (m.mono _ _ (one_sub hi) (sub_trans v s))
    first
    | omega
    | rename_i k ih
      have y := ih (X := X ∩ P) (by sets) (by omega)
      have z := ih (X := X ∩ Q) (by sets) (by omega)
      have e := n_mono (show X \ {i} ⊆ (X ∩ P) ∪ (X ∩ Q) by sets)
      have := n_un (X ∩ P) (X ∩ Q)
      rw [n_erase hi] at e
      rw [binarySize]
      omega

theorem slice_next (m : Weight f I) (sub : X ⊆ I) (ne : X ≠ ∅)
    (level : ∀ i, i ∈ X → f {i} = a) (nn : 0 ≤ c) (bound : f I ≤ a + c)
    (up : ∀ i, i ∈ X → 0 ≤ Dg i ∧ Dg i ≤ h) :
    ∃ U, U ⊆ X ∧ U ≠ ∅ ∧ n U ≤ (2 : Int)^(c.toNat+1)-1 ∧
      Tests f I X U Dg ∧ ∀ i, i ∈ X → ∃ j, j ∈ U ∧ Dg i ≤ Dg j := by
  obtain ⟨i,t⟩ := nonempty.mp ne
  by_cases yes : f ∅ < a
  · obtain ⟨U,w,_,u,z⟩ := greedy I f (X := X) (score := Dg) (fun i t => (up i t).1)
    have tall : ∀ k, k ∈ X → ∃ j, j ∈ U ∧ Dg k ≤ Dg j := by
      intro k b
      obtain ⟨P,p,_,out⟩ := m.complete (i := k) (empty_sub _)
        (by rw [empty_un,level k b]; exact yes)
      obtain ⟨j,r,d,_⟩ := z k b P P p p (by sets)
      exact ⟨j,r,d⟩
    obtain ⟨j,v,_⟩ := tall i t
    refine ⟨U,w,nonempty_of v,?_,z,tall⟩
    rw [← binary_eq]
    exact slice_size (a:=a) m u (sub_trans w sub) (fun k p => Int.le_of_eq (level k (w p)).symm)
      _ (sub_refl _) (by have := m.mono _ _ (sub_trans w sub) (sub_refl _); omega)
  obtain ⟨j,k,b⟩ := maximize X Dg h (fun j u => (up j u).2) i t
  change j ∈ X at k
  refine ⟨{j},one_sub k,nonempty_of (show j ∈ ({j} : S α) from rfl),?_,?_,
    fun i t => ⟨j,rfl,b i t⟩⟩
  · rw [n_one]
    have := pow_two_bigger (c.toNat+1)
    omega
  intro y p P Q w _ miss
  have z := sub p
  have no : y ∉ P := fun r => miss (Or.inl r)
  have y' := m.inc ∅ P (empty_sub _) w.1 y z no (w.2 y z no)
  rw [empty_un,level y p] at y'
  omega


def otherHigh (X : S α) (Dg : α → Int) (i : α) := tall Dg i (X \ {i})

structure Layering (f : S α → Int) (I X : S α) (Dg ℓ : α → Int) (c : Int) : Prop where
  nn : ∀ i, i ∈ X → 0 ≤ ℓ i
  size : ∀ k, n (groupAt X ℓ k) ≤ (2 : Int)^(c.toNat+1)-1
  some : ∀ i, i ∈ X → 0 < ℓ i → otherHigh X Dg i ≠ ∅
  many : ∀ i, i ∈ X → ∀ P Q, Flat f I P → Flat f I Q → i ∉ P ∪ Q →
    ℓ i ≤ n (otherHigh X Dg i \ (P ∪ Q))

theorem slice_layers {X : S α} (m : Weight f I) (sub : X ⊆ I)
    (level : ∀ i, i ∈ X → f {i} = a) (nn : 0 ≤ c) (bound : f I ≤ a + c)
    (up : ∀ i, i ∈ X → 0 ≤ Dg i ∧ Dg i ≤ h) :
    ∃ ℓ, Layering f I X Dg ℓ c := by
  classical
  by_cases ne : X = ∅
  · subst X
    refine ⟨fun _ => 0,fun _ _ => Int.le_refl _,?_,fun _ m => False.elim m,
      fun _ m => False.elim m⟩
    intro k
    rw [show groupAt ∅ (fun _ : α => (0 : Int)) k = ∅ by exact sub_anti (fun _ l => l.1) (empty_sub _),n_zero]
    have := pow_two_bigger (c.toNat+1)
    omega
  obtain ⟨U,e,b,small,test,tall⟩ := slice_next m sub ne level nn bound up
  obtain ⟨r,v⟩ := slice_layers m (sub_trans (sub_sd X U) sub)
    (fun i p => level i p.1) nn bound (fun i p => up i p.1)
  let ℓ := fun i => if i ∈ U then (0 : Int) else r i+1
  refine ⟨ℓ,?_,?_,?_,?_⟩
  · intro i hi
    by_cases t : i ∈ U
    · simp [ℓ,t]
    rw [show ℓ i = r i+1 from ite_eq_right t]
    have := v.nn i ⟨hi,t⟩
    omega
  · intro k
    by_cases z : k = 0
    · apply Int.le_trans _ small
      apply n_mono
      rintro i ⟨p,q⟩
      by_cases w : i ∈ U
      · exact w
      rw [show ℓ i = r i+1 from ite_eq_right w] at q
      have := v.nn i ⟨p,w⟩
      omega
    apply Int.le_trans _ (v.size (k-1))
    apply n_mono
    rintro i ⟨p,q⟩
    have g : i ∉ U := fun d => z (q.symm.trans (ite_eq_left d))
    rw [show ℓ i = r i+1 from ite_eq_right g] at q
    exact ⟨⟨p,g⟩,by omega⟩
  · intro i t k
    obtain ⟨j,p,w⟩ := tall i t
    have u : i ∉ U := fun d => by rw [show ℓ i = 0 from ite_eq_left d] at k; omega
    exact nonempty_of (show j ∈ otherHigh X Dg i from ⟨⟨e p,fun a => u ((mem_one.mp a) ▸ p)⟩,w⟩)
  intro i t P Q p q no
  by_cases g : i ∈ U
  · rw [show ℓ i = 0 from ite_eq_left g]
    exact n_nonneg _
  rw [show ℓ i = r i+1 from ite_eq_right g]
  obtain ⟨j,l,hg,miss⟩ := test i t P Q p q no
  have w := v.many i ⟨t,g⟩ P Q p q no
  have st : otherHigh (X \ U) Dg i \ (P ∪ Q) ⊆ otherHigh X Dg i \ (P ∪ Q) :=
    fun _ k => ⟨⟨⟨k.1.1.1.1,k.1.1.2⟩,k.1.2⟩,k.2⟩
  have big := n_lt st (by
    intro eq
    have a : j ∈ otherHigh X Dg i \ (P ∪ Q) :=
      ⟨⟨⟨e l,fun a => g ((mem_one.mp a) ▸ l)⟩,hg⟩,miss⟩
    rw [← eq] at a
    exact a.1.1.1.2 l)
  omega
termination_by (n X).toNat
decreasing_by rw [n_sd e]; have := n_pos b; have := n_nonneg (X \ U); rw [n_sd e] at this; omega

end Depth.Oracle
