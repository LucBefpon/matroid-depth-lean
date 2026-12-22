/-
Minimal sets preserving every compatible change on marked labels.
Only children avoiding all marks count against the arity bound.
-/
import Boundary
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {C D : α → S α} {H : Nat}

/-- A record of the actual selections and omissions, in restoration order.
The selected indices can vary from one step to the next. -/
inductive Trace (M : Mat α) (A : S α) (H : Nat) : S α → S α → Prop where
  | id (E : S α) : Trace M A H E E
  | batch {E B I L Y : S α} {C : α → S α} (fam : Parts M E B I C)
      (base : A ⊆ B) (ready : ∀ i, i ∈ I \ L → Ready M B I C L (H+1) i)
      (omits : Y ⊆ I \ L) : Trace M A H (E \ joined C Y) E
  | trans {D E X : S α} (a : Trace M A H D E) (b : Trace M A H E X) : Trace M A H D X

structure Preserves (M : Mat α) (E A : S α) (H : Nat) (Z : S α) : Prop where
  marks : A ⊆ Z
  sub : Z ⊆ E
  lift : ∀ N Q, Compatible M N E A Q → ∀ t, t ≤ (H : Int) →
    Lifts N (Z ∪ Q) (E ∪ Q) t
  trace : Trace M A H Z E

structure Reduced (M : Mat α) (E A : S α) (H : Nat) : Prop where
  marks : A ⊆ E
  tree : HasTree M E H
  min : ∀ Z, Preserves M E A H Z → Z = E

theorem reduce_exists (tr : HasTree M E H) (s : A ⊆ E) :
    ∃ Z, Preserves M E A H Z ∧ Reduced M Z A H := by
  have q : Preserves M E A H E := ⟨s,sub_refl _,fun _ _ _ _ _ => Lifts.id _ _ _,Trace.id _⟩
  obtain ⟨Z,p,low⟩ := small_set (Preserves M E A H) E q
  refine ⟨Z,p,p.marks,tr.restrict p.sub,?_⟩
  intro Y a
  apply low _ a.sub
  exact ⟨a.marks,sub_trans a.sub p.sub,fun N Q c t b =>
    (a.lift N Q (c.restrict p.sub) t b).trans (p.lift N Q c t b),a.trace.trans p.trace⟩

theorem Reduced.few (small : Reduced M E A H) (fam : Parts M E B I C) (a : A ⊆ B)
    (bound : excess M B C I ≤ (H : Int)) :
    n I ≤ keepBudget H := by
  obtain ⟨L,_,b,ready⟩ := fam.select small.tree bound
  by_cases fit : I ⊆ L
  · exact Int.le_trans (n_mono fit) b
  obtain ⟨i,p,q⟩ := not_sub fit
  have u : ({i} : S α) ⊆ I \ L := one_sub ⟨p,q⟩
  have sc := fam.scope (one_sub p)
  have fix : A ⊆ E \ joined C {i} := by have := small.marks; sets
  have eq := small.min (E \ joined C {i}) ⟨fix,sub_sd _ _,by
    intro N Q c t le
    have sub := sub_trans sc (sub_sd _ _)
    rw [show (E \ joined C {i}) ∪ Q = (E ∪ Q) \ joined C {i} by have := c.dis; sets]
    exact (fam.transfer a c).restore (fun i m => fam.ready_transfer a c (ready i m))
      (by omega) u,Trace.batch fam a ready u⟩
  obtain ⟨x,m⟩ := nonempty.mp (fam.comp i p).2.1
  have z : x ∈ joined C {i} := ⟨i,rfl,m⟩
  have := (sc z).1
  exfalso; sets

theorem Reduced.unmarked (red : Reduced M E A H)
    (va : Valid M E R F) (fa : ∀ i, i ∈ R → F i ⊆ E)
    (sh : Short E R F H)
    (cl : Cluster E R F X) (s : X ⊆ E) (ne : X ≠ ∅)
    (fam : Siblings R F X I D) (dj : Disj A (joined D I)) : n I ≤ branching H := by
  obtain ⟨J,z,width,summ⟩ := fam.protect va fa cl s
  obtain ⟨C,g⟩ := (fam.sub z).choose_parts s M summ
  have cap := ancestor_bound sh s ne
  have budget := (fam.sub z).budgets va fa cl s
  have eq : E \ (E \ joined D J) = joined D J := by
    have := sub_trans (fam.sub z).scope s
    sets
  have cover := g.scope (sub_refl _)
  rw [eq] at cover
  have le := con_loss M (E \ joined D J) cover
  have bound : excess M (E \ joined D J) C J ≤ (H : Int) := by
    unfold excess
    omega
  have a : A ⊆ E \ joined D J := by have := red.marks; have := join_sub D z; sets
  have := red.few g a bound
  unfold branching
  omega

theorem marked_count {I : S α} (fam : Siblings R F X I D)
    (hits : ∀ i, i ∈ I → Hit (D i) A) :
    n I ≤ n (joined D I ∩ A) := by
  by_cases ne : I = ∅
  · rw [ne,n_zero]; exact n_nonneg _
  obtain ⟨i,m⟩ := nonempty.mp ne
  have u := marked_count (fam.sub (sub_sd I {i})) (fun j h => hits j h.1)
  have sub := join_sub D (sub_sd I {i})
  obtain ⟨x,p,q⟩ := hits i m
  have xj : x ∈ joined D I := ⟨i,m,p⟩
  have strict := n_lt (show joined D (I \ {i}) ∩ A ⊆ joined D I ∩ A by sets)
    (show joined D (I \ {i}) ∩ A ≠ joined D I ∩ A by rw [fam.erase m]; sets)
  rw [n_erase m] at u
  omega
termination_by (n I).toNat
decreasing_by have := n_erase m; have := n_nonneg (I \ {i}); omega

theorem Reduced.arity (red : Reduced M E A H)
    (va : Valid M E R F) (fa : ∀ i, i ∈ R → F i ⊆ E)
    (sh : Short E R F H)
    (cl : Cluster E R F X) (s : X ⊆ E) (ne : X ≠ ∅)
    (fam : Siblings R F X I D) : n I ≤ branching H + n (X ∩ A) := by
  let J : S α := fun i => i ∈ I ∧ Hit (D i) A
  have u : J ⊆ I := fun _ h => h.1
  have marked := marked_count (fam.sub u) (A := A) (fun _ m => m.2)
  have a := (fam.sub u).scope
  have b := n_mono (show joined D J ∩ A ⊆ X ∩ A by sets)
  have dis : Disj A (joined D (I \ J)) := by
    intro x p q
    obtain ⟨i,y,z⟩ := mem_join.mp q
    exact y.2 ⟨y.1,x,z,p⟩
  have rest := red.unmarked va fa sh cl s ne (fam.sub (sub_sd _ _)) dis
  rw [n_sd u] at rest
  omega

theorem sum_marked {I : S α} (fam : Siblings R F X I D)
    (s : ∀ i, i ∈ I → n (D i) ≤ (1 + n (D i ∩ A)) * d) :
    n (joined D I) ≤ (n I + n (joined D I ∩ A)) * d := by
  by_cases ne : I = ∅
  · have eq : joined D I = ∅ := by apply s_ext.mpr; intro x; simp [mem_join,ne]
    rw [eq,ne,show (∅ : S α) ∩ A = ∅ by sets,n_zero,Int.add_zero,Int.zero_mul]
    omega
  obtain ⟨i,m⟩ := nonempty.mp ne
  have ih := sum_marked (fam.sub (sub_sd I {i})) (fun j p => s j p.1)
  have eq := join_insert D (I \ {i}) i
  rw [split_one m] at eq
  have dj : Disj (joined D (I \ {i}) ∩ A) (D i ∩ A) := by rw [fam.erase m]; sets
  have count := dj.add
  rw [show (joined D (I \ {i}) ∩ A) ∪ (D i ∩ A) = joined D I ∩ A by
      have u := eq; sets] at count
  have a := n_un (joined D (I \ {i})) (D i)
  rw [← eq] at a
  have b := s i m
  rw [count,show n I + (n (joined D (I \ {i}) ∩ A) + n (D i ∩ A)) =
      (n (I \ {i}) + n (joined D (I \ {i}) ∩ A)) + (1 + n (D i ∩ A)) by
        rw [n_erase m]; omega, Int.add_mul]
  omega
termination_by (n I).toNat
decreasing_by have := n_erase m; have := n_nonneg (I \ {i}); omega

end Depth.Oracle
