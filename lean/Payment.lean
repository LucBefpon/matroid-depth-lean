/-
Disjoint demands and the shared-rank charges at a single path extension
or at a terminal fork. Variables U and J are respectively the unmarked
visible ground and the set of marked rows.
-/
import Bill
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


def shared (M : Mat α) (B X : S α) := M X - (M ／ B) X

theorem shared_mono (M : Mat α) (B : S α) (s : X ⊆ Y) :
    shared M B X ≤ shared M B Y := con_loss _ _ s

theorem shared_eq (M : Mat α) (u : B ⊆ U) (e : U ⊆ E) (t : T ⊆ U \ B)
    (q : shared M B T = border M E (E \ B)) :
    M (E \ B) - M (U \ B) = M E - M U := by
  have s := sub_trans u e
  have f := shared_mono M B t
  have g := shared_mono M B (show U \ B ⊆ E \ B by sets)
  rw [q,border_swap M s] at f
  unfold shared at f g
  unfold border loss at f
  rw [con_r,split_un' u] at f
  rw [con_r,con_r,split_un' u,split_un' s] at g
  omega

theorem pooled_on (M : Mat α) (B U : S α) (X Y : S α) (dj : Disj X Y) :
    loss (M ／ B) U X + loss M (U \ B) Y ≤
      (M ／ B) U + shared M B (U \ B) - shared M B ((U \ B) ∩ X) := by
  have b := (M ／ B).subadd (U \ X) ((U \ B) ∩ X)
  have m := M.mono (show (U \ B) ∩ X ⊆ (U \ B) \ Y by sets)
  have e : (M ／ B) ((U \ X) ∪ ((U \ B) ∩ X)) = (M ／ B) (U \ B) := by
    rw [con_r,con_r,show B ∪ ((U \ X) ∪ ((U \ B) ∩ X)) = B ∪ (U \ B) by sets]
  rw [e] at b
  unfold shared loss
  omega

def toll (M : Mat α) (B U X : S α) :=
  min (shared M B (U \ B)) (2 * shared M B (U \ B) -
    shared M B ((U \ B) ∩ X) - shared M B ((U \ B) \ X))

theorem pooled_end (M : Mat α) (u : B ⊆ U) (X : S α) :
    loss M (U \ B) X + loss M (U \ B) ((U \ B) \ X) ≤ (M ／ B) U + toll M B U X := by
  have a := (M ／ B).subadd ((U \ B) ∩ X) ((U \ B) \ X)
  have b := M.subadd ((U \ B) ∩ X) ((U \ B) \ X)
  rw [show (U \ B) ∩ X ∪ ((U \ B) \ X) = U \ B by sets] at a b
  have v : (M ／ B) (U \ B) = (M ／ B) U := by rw [con_r,con_r,split_un' u,un_of_sub u]
  unfold loss toll shared
  rw [show (U \ B) \ ((U \ B) \ X) = (U \ B) ∩ X by sets]
  omega

variable {book : Forecast α}

structure Pool (M N : Mat α) (E A V B U R : S α) (F G : α → S α)
    (book : Forecast α) : Prop where
  vis : Visible M N E V A
  va : Share N V R F
  old : Forest R F G
  base : A ⊆ B
  lo : B ⊆ U
  hi : U ⊆ V
  est : Estimate R G book
  allocation : ∀ L, Visible M L E V A → Share L V R F → Allocation L V U R R F G book
  span : M (E \ B) - M (U \ B) = M E - M U

theorem Pool.total (f : Pool M N E A V B U R F G book) :
    book.total + (M ／ B) U = (M ／ B) V := by
  obtain ⟨_,_,_,k,_⟩ := f.allocation _ f.vis f.va
  have a := sub_trans f.lo f.hi
  have t := f.vis.same (sub_trans f.base f.lo) f.hi
  rw [con_r,con_r,un_of_sub f.lo,un_of_sub a]
  omega

theorem Pool.retained (f : Pool M N E A V B U R F G book) :
    shared M B (U \ B) = border M E (E \ B) := by
  have t := f.span
  have s := sub_trans f.lo (sub_trans f.hi f.vis.sub)
  rw [border_swap _ s]
  unfold shared border loss
  rw [con_r,split_un' f.lo]
  omega

theorem first_payment (a : Forest R F G) (s : W ⊆ R) (m : Separate W G)
    (safe : ∀ i, i ∈ W → i ∈ Q ∨ border (M ／ (V \ F i)) E (E \ B) = 0) :
    tally W (firstDemand M E V B Q F) ≤ (M ／ B) V := by
  apply Int.le_trans _ ((a.separate s m).charged (M ／ B) V)
  apply tally_mono
  intro i p
  unfold firstDemand
  rcases safe i p with h|h
  · rw [ite_eq_left h]; omega
  rw [h]; split <;> omega

theorem term_away (s : Separate W F) (no : Disj W Q) (M : Mat α) (U B : S α) :
    tally W (lastTerm M U B Q F) ≤ loss M (U \ B) (joined F W) := by
  apply Int.le_trans _
    (s.aggregate (loss M (U \ B)) (loss_nn _ _ _) (fun _ _ => loss_add _ _))
  apply tally_mono
  intro i p
  exact Int.le_of_eq (ite_eq_right (no p))

theorem Pool.pay_on (f : Pool M N E A V B U R F G book) (q : Path R G Q)
    (s : W ⊆ R) (m : Separate W G) (w : i ∈ W) (x : i ∈ Q) :
    tally W (secondDemand M U B Q F book) + book.saved (Q \ G i) ≤
      (M ／ B) V + (shared M B (U \ B) - shared M B ((U \ B) ∩ F i)) := by
  let T := W \ {i}
  have sub : T ⊆ W := sub_sd _ _
  have dis : Disj T Q := by
    intro j h t
    have dj := m w h.1 (fun e => h.2 e.symm)
    rcases q.2.2 _ x _ t with b|b
    · exact dj (f.old.self _ (s w)) b
    exact dj b (f.old.self _ (s h.1))
  have sf := f.old.separate s m
  have left : lastTerm M U B Q F i = loss (M ／ B) U (F i) := ite_eq_left x
  have right := term_away (sf.sub sub) dis M U B
  have add := pooled_on M B U (F i) (joined F T) (sf.rest w)
  have free : Disj (joined G W) (Q \ G i) := by
    rintro l ⟨j,a,b⟩ ⟨h,no⟩
    have u : j ∈ Q := q.2.1 _ h _ (s a) b
    by_cases e : j = i
    · subst j; exact no b
    exact dis ⟨a,e⟩ u
  have := f.est.cuts _ s m _ free
  have := f.total
  unfold secondDemand
  rw [tally_add book.charge (lastTerm M U B Q F),tally_erase w (lastTerm M U B Q F),left]
  unfold T at *
  omega

theorem Pool.pay_end (f : Pool M N E A V B U R F G book) (q : Path R G Q)
    (fit : ∀ i, i ∈ R → F i ⊆ V)
    (s : W ⊆ R) (m : Separate W G) (dis : Disj W Q) :
    tally W (secondDemand M U B Q F book) + book.saved Q ≤
      (M ／ B) V + toll M B U (cone V F Q) := by
  let X := cone V F Q
  let L : S α := fun i => i ∈ W ∧ F i ⊆ X
  have sub : L ⊆ W := fun _ p => p.1
  have out := sub_sd W L
  have l : joined F L ⊆ X := join_cover (fun _ p => p.2)
  have r : Disj (joined F (W \ L)) X := by
    rintro z ⟨i,a,h⟩ t
    have e := q.dichotomy f.old (fit _ (s a.1)) (s a.1) (fun u => dis a.1 u)
    exact (e.resolve_left (fun p => a.2 ⟨a.1,p⟩)) h t
  have sf := f.old.separate s m
  have left := term_away (sf.sub sub) (dis.shrink sub (sub_refl _)) M U B
  have right := term_away (sf.sub out) (dis.shrink out (sub_refl _)) M U B
  have y := loss_mono M (U \ B) l
  have z := loss_mono M (U \ B) (show joined F (W \ L) ⊆ AllSet \ X by sets)
  have add := pooled_end M f.lo X
  have free : Disj (joined G W) Q := by
    rintro k ⟨i,p,h⟩ t
    exact dis p (q.2.1 _ t _ (s p) h)
  have := f.est.cuts _ s m _ free
  have := f.total
  unfold secondDemand
  rw [tally_add book.charge (lastTerm M U B Q F),tally_split sub (lastTerm M U B Q F)]
  unfold loss at z add
  rw [show (U \ B) \ (AllSet \ X) = (U \ B) \ ((U \ B) \ X) by sets] at z
  unfold loss at right left y
  unfold X at *
  omega


/-- No marks are needed when all the required edges already fit. -/
theorem simple_rebuild (vis : Visible M N E V B) (va : Share N V R F)
    (sh : Short V R F t) (a : Forest R F G) (p : Path R G Q)
    (tr : HasTree (M ／ B) (E \ B) h) (fit : n Q + h ≤ t)
    (safe : ∀ i, i ∈ R → i ∉ Q → border (M ／ (V \ F i)) E (E \ B) = 0) :
    CommonPlan M E V B R F t := by
  apply rebuild_if (D:=∅) vis va sh a p tr (sub_refl _) vis.base (by rwa [sd_empty])
    (firstDemand M E V B Q F) (fun _ v m _ r => first_fee v m a r)
  intro W s m
  rw [empty_sd,n_zero,Int.add_zero]
  exact first_payment a s m (fun i w => Classical.or_iff_not_imp_left.mpr (safe _ (s w)))

/-- The local charges suffice simultaneously for every possible witness
rank. No rank value in the hidden matroid enters the choice of erasures. -/
theorem Pool.rebuild (f : Pool M N E A V B U R F G book) (sh : Short V R F t)
    (fit : ∀ i, i ∈ R → F i ⊆ V) (p : Path R G P) (q : Path R G Q) (sub : P ⊆ Q)
    (tr : HasTree (M ／ B) (E \ B) h) (space : n P + h ≤ t)
    (safe : ∀ i, i ∈ R → i ∉ P → ¬P ⊆ route R G i →
      border (M ／ (V \ F i)) E (E \ B) = 0)
    (walk : ∀ i, i ∈ Q → i ∉ P → shared M B (U \ B) - shared M B ((U \ B) ∩ F i)
          + max 0 (n (Q \ G i) - (t-h)) ≤ book.saved (Q \ G i))
    (last : toll M B U (cone V F Q) + max 0 (n Q - (t-h)) ≤ book.saved Q) :
    CommonPlan M E V A R F t := by
  obtain ⟨D,_,le,size,fees⟩ := q.forced f.old (d:=t-h) (by have := n_nonneg P; omega)
  have hi := sub_trans f.lo f.hi
  apply rebuild_if (D:=D) f.vis f.va sh f.old q tr f.base hi (by omega)
    (demand M E V U B Q F book) (fun _ v va _ r =>
      demand_enough (v.bigger f.base hi) f.lo f.hi f.span (f.allocation _ v va) f.old va Q r)
  intro W s m
  by_cases z : Hit W P
  · obtain ⟨i,w,r⟩ := z
    have early : n (D \ G i) = 0 := by
      have u : Q \ G i ⊆ P := by
        intro j b
        exact p.2.1 _ r _ (q.1 b.1) ((q.2.2 _ (sub r) _ b.1).resolve_right b.2)
      have := n_mono u
      rw [fees _ (sub r)]; omega
    have e := in_union G w
    have d := n_mono (show D \ joined G W ⊆ D \ G i by sets)
    have ok : ∀ j, j ∈ W → j ∈ Q ∨ border (M ／ (V \ F j)) E (E \ B) = 0 := by
      intro j g
      by_cases b : j ∈ Q
      · exact Or.inl b
      right
      apply safe j (s g) (fun k => b (sub k))
      intro v
      have ne : i ≠ j := fun eq => b (eq ▸ sub r)
      exact m w g ne (v r).2 (f.old.self _ (s g))
    have a := first_payment f.old s m ok
    have := tally_mono (X:=W) (f:=demand M E V U B Q F book) (g:=firstDemand M E V B Q F)
      (fun _ _ => Int.min_le_left _ _)
    omega
  have := tally_mono (X:=W) (f:=demand M E V U B Q F book) (g:=secondDemand M U B Q F book)
    (fun _ _ => Int.min_le_right _ _)
  by_cases l : Hit W Q
  · obtain ⟨i,w,r⟩ := l
    have h₁ := f.pay_on q s m w r
    have h₂ := walk i r (fun g => z ⟨i,w,g⟩)
    have e := in_union G w
    have d := n_mono (show D \ joined G W ⊆ D \ G i by sets)
    rw [fees _ r] at d
    omega
  have h₁ := f.pay_end q fit s m (by sets)
  have d := n_mono (sub_sd D (joined G W))
  omega

end Depth.Oracle
