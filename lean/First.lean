/-
The first row of a connected summand is common to all of its labels.
It belongs to the short extension of the assigned path. The count
uses the real descendant order even when edge scopes coincide.
-/
import Walk
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


theorem first_row (f : Forest R F G) (s : T ⊆ R)
    (va : Valid M C T F) (cc : Conn M C) (pos : 0 < M C)
    (fit : C ⊆ V) (sh : Short V R F t)
    (depth : ∀ h, HasTree M C h → d ≤ h) :
    ∃ i, i ∈ T ∧ C ⊆ F i ∧ n (route R G i) ≤ t-d+1 := by
  have ne : T ≠ ∅ := by have e := va.size; intro k; rw [k,n_zero] at e; omega
  obtain ⟨j,h⟩ := nonempty.mp ne
  obtain ⟨i,p,top⟩ := maximize (fun i => i ∈ T) (fun i => n (G i))
    (n R) (fun i k => n_mono (f.rows _ (s k))) j h
  have no (k : α) (v : k ∈ T) (a : i ∈ G k) : i = k := by
    by_cases e : k = i
    · exact e.symm
    have := f.nested (s v) a e
    have := top k v
    omega
  have dis : Disj (paths T F (C ∩ F i)) (paths T F (C \ F i)) := by
    rintro k ⟨u,x,⟨_,a⟩,b⟩ ⟨_,y,⟨_,e⟩,v⟩
    rcases f.cmp (s p) (s u) ⟨x,a,b⟩ with l|l
    · exact e (by rw [no _ u l]; exact v)
    exact e (f.labels (s p) l v)
  have hit := va.share.edge_hits p
  have spl : Summ M C (C ∩ F i) := by
    apply (summ_iff (by sets)).mpr
    rw [show C \ (C ∩ F i) = C \ F i by sets]
    have := va.cover (show C ∩ F i ⊆ C by sets)
    have := va.cover (sub_sd C (F i))
    have b := n_mono (show paths T F (C ∩ F i) ∪ paths T F (C \ F i) ⊆ T by scopes)
    rw [dis.add,va.size] at b
    omega
  have eq := cc.2 spl (by sets)
  have contained : C ⊆ F i := by sets
  refine ⟨i,p,contained,?_⟩
  have root : i ∈ route R G i := ⟨s p,f.self _ (s p)⟩
  have len : ∀ ⦃x⦄, x ∈ C → n (above T F {x}) ≤ t - (n (route R G i) - 1) := by
    intro x m
    have dj : Disj (above T F {x}) (route R G i \ {i}) :=
      fun _ u v => v.2 (no _ u.1 v.1.2).symm
    have up : above T F {x} ∪ (route R G i \ {i}) ⊆ above R F {x} := by
      rintro k (u|u)
      · exact ⟨s u.1,u.2⟩
      exact ⟨u.1.1,one_sub (f.labels u.1.1 u.1.2 (contained m))⟩
    have e := Int.le_trans (n_mono up) (sh.2 (fit m))
    rw [dj.add,n_erase root] at e
    omega
  have h₀ : 0 ≤ t - (n (route R G i) - 1) := by
    obtain ⟨x,m,_⟩ := hit
    exact Int.le_trans (n_nonneg _) (len m)
  have := depth _ ⟨T,F,va,h₀,len⟩
  omega

/-- Height and incidence data needed for one component. -/
structure Pays (M : Mat α) (C R : S α) (F G : α → S α) (t : Int) (S' : S α) : Prop where
  conn : Conn M C
  pos : 0 < M C
  forced : ∃ d, (∀ h, HasTree M C h → d ≤ h) ∧
    ∀ i, i ∈ R → C ⊆ F i → n (route R G i) ≤ t-d+1 → i ∈ S'

variable {S' : S α}

theorem Pays.hit (a : Pays M C R F G t S') (f : Forest R F G) (s : T ⊆ R)
    (va : Valid M C T F) (fit : C ⊆ V) (sh : Short V R F t) : Hit T S' := by
  obtain ⟨_,d,g⟩ := a.forced
  obtain ⟨i,v,u,h⟩ := first_row f s va a.conn a.pos fit sh d
  exact ⟨i,v,g i (s v) u h⟩


variable {C' : α → S α}

theorem split_mark {I U T : S α}
    (f : Forest R F G) (sh : Short V R F t)
    (pr : Valid N U T F) (s : T ⊆ R) (u : U ⊆ V) (a : A ⊆ U)
    (dj : Separate I C') (present : joined C' I ⊆ U)
    (base : Disj A (joined C' I))
    (pay : ∀ i, i ∈ I → Pays M (C' i) R F G t S')
    (fixed : ∀ i, i ∈ I → ∀ B, A ⊆ B → B ⊆ V → Disj B (C' i) →
      EqOn (N ／ B) M (C' i)) :
    ∃ J, J ⊆ T ∧ Valid N (U \ joined C' I) (T \ J) F ∧ n I ≤ n (J ∩ S') := by
  by_cases e : I = ∅
  · subst I
    exact ⟨∅,empty_sub _,by rw [join_nil,sd_empty,sd_empty]; exact pr,by rw [n_zero]; exact n_nonneg _⟩
  obtain ⟨i,w⟩ := nonempty.mp e
  have into := sub_trans (in_union C' w) present
  have ab : A ⊆ U \ C' i := fun _ p => ⟨a p,fun t => base p (in_union C' w t)⟩
  have hi := sub_trans (sub_sd U (C' i)) u
  obtain ⟨D,h,d,r⟩ := pr.split (sub_sd U (C' i))
  rw [show U \ (U \ C' i) = C' i by sets] at r
  have z := fixed i w _ ab hi (sd_disj _ _)
  have val : Valid M (C' i) (T \ D) F := r.eqOn z
  obtain ⟨k,m,p⟩ := (pay i w).hit f (sub_trans (sub_sd _ _) s) val (sub_trans into u) sh
  have sub := sub_sd I {i}
  have off := dj.rest w
  have vis := sub_trans (join_sub C' sub) present
  have left : joined C' (I \ {i}) ⊆ U \ C' i := by sets
  obtain ⟨L,ul,new,ct⟩ := split_mark f sh d (sub_trans h s) hi ab (dj.sub sub) left
    (base.shrink (sub_refl _) (join_sub C' sub)) (fun j x => pay j (sub x))
    (fun j x => fixed j (sub x))
  refine ⟨(T \ D) ∪ L,un_sub (sub_sd _ _) (sub_trans ul h),?_,?_⟩
  · rw [show T \ (T \ D ∪ L) = D \ L by sets]
    rw [show (U \ C' i) \ joined C' (I \ {i}) = U \ (joined C' (I \ {i}) ∪ C' i) by sets,
      ← join_insert,split_one w] at new
    exact new
  have e := n_mono (show (L ∩ S') ∪ {k} ⊆ (T \ D ∪ L) ∩ S' by sets)
  have r : Disj (L ∩ S') {k} := by sets
  rw [r.add,n_one] at e
  rw [n_erase w] at ct
  omega
termination_by (n I).toNat
decreasing_by rw [n_erase w]; have := n_pos e; omega

variable {O : S α}

theorem fixed_after_reserve (g : Visible M N E V A) (c : C ⊆ V)
    (free : border (M ／ O) E C = 0)
    (u : A ∪ O ⊆ B) (b : B ⊆ V) (no : Disj B C) :
    EqOn (N ／ B) (M ／ (E \ C)) C := by
  have s := sub_trans c g.sub
  have w := border_anti M s (sub_trans (sub_right _ _) u) (sub_trans b g.sub)
  have z : border (M ／ B) E C = 0 := by have := border_nn (M ／ B) s; omega
  have q := (border_summ s).mp z
  have eq := q.2.symm.eqOn
  rw [con_con,un_of_sub (show B ⊆ E \ C by have := g.sub; sets)] at eq
  exact ((g.con (sub_trans (sub_left _ _) u) b).symm.sub c).trans eq.symm
end Depth.Oracle
