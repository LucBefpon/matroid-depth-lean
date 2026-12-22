/-
Explicit mark bounds depending only on local private ranks, label
scopes and the common allowed positions for the first marks. Capping
the private capacity one below full rank preserves superadditivity.
-/
import Tally
import First
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


def lessOne (M : Mat α) (C X : S α) := min (loss M C X) (M C-1)

theorem lessOne_add (cc : Conn M C) (dj : Disj X Y) :
    lessOne M C X + lessOne M C Y ≤ lessOne M C (X ∪ Y) := by
  have w := loss_add M C dj
  suffices lessOne M C X + lessOne M C Y ≤ M C-1 by unfold lessOne at *; omega
  by_cases empty : Disj C X
  · unfold lessOne loss
    rw [show C \ X = C by sets]
    omega
  by_cases empty' : Disj C Y
  · unfold lessOne loss
    rw [show C \ Y = C by sets]
    omega
  have st : M C < M (C \ X) + M (C \ Y) := by
    apply Int.lt_of_not_ge
    intro u
    have b : Summ M C (C \ X) := by
      apply (summ_iff (sub_sd _ _)).mpr
      have := M.mono (show C \ (C \ X) ⊆ C \ Y by sets)
      omega
    have := cc.2 b (by sets)
    sets
  unfold lessOne loss
  omega

theorem loss_total (M : Mat α) (C X : S α) : loss M C X ≤ M C := by
  unfold loss
  have := M.nonneg (C \ X)
  omega

theorem Separate.aggregate {W : S α} (v : Separate W F) (f : S α → Int)
    (z : 0 ≤ f ∅) (add : ∀ X Y, Disj X Y → f X + f Y ≤ f (X ∪ Y)) :
    tally W (fun i => f (F i)) ≤ f (joined F W) := by
  by_cases e : W = ∅
  · rwa [e,join_nil,tally_nil]
  obtain ⟨i,t⟩ := nonempty.mp e
  have q := (v.sub (sub_sd W {i})).aggregate f z add
  have b := add _ _ (v.rest t).sym
  rw [← join_insert,split_one t] at b
  rw [tally_erase t]
  omega
termination_by (n W).toNat
decreasing_by rw [n_erase t]; have := n_pos e; omega

theorem Separate.charged (v : Separate W F) (M : Mat α) (C : S α) :
    tally W (fun i => loss M C (F i)) ≤ M C :=
  Int.le_trans (v.aggregate (loss M C) (loss_nn _ _ _) (fun _ _ => loss_add _ _)) (loss_total _ _ _)

theorem Separate.discount (v : Separate W F) (cc : Conn M C) (pos : 0 < M C) :
    tally W (fun i => lessOne M C (F i)) ≤ M C - 1 := by
  have z : 0 ≤ lessOne M C ∅ := by
    have := loss_nn M C ∅
    unfold lessOne
    omega
  exact Int.le_trans (v.aggregate (lessOne M C) z (fun _ _ => lessOne_add cc))
    (Int.min_le_right _ _)

variable {C' : α → S α}

/-- For one level, compute the mark cap directly without an assignment. -/
noncomputable def branchCap (M : Mat α) (I : S α) (C : α → S α) (T X Y : S α) :=
  min (tally I (fun i => loss M (C i) X))
      (tally I (fun i => lessOne M (C i) X) + n (Y ∩ T))

noncomputable def totalCap (M : Mat α) (I : S α) (C : α → S α) :=
  tally I (fun i => M (C i))

theorem tally_minus {I : S α} (f : α → Int) :
    tally I (fun i => f i-1) = tally I f - n I := by
  by_cases z : I = ∅
  · rw [z,tally_nil,tally_nil,n_zero]; omega
  obtain ⟨i,k⟩ := nonempty.mp z
  rw [tally_erase k,tally_erase k f,tally_minus (I:=I \ {i}) f,n_erase k]
  omega
termination_by (n I).toNat
decreasing_by rw [n_erase k]; have := n_pos z; omega

theorem branchCap.full (v : Separate W F) (M : Mat α) (I T : S α)
    (C' G : α → S α) :
    tally W (fun w => branchCap M I C' T (F w) (G w)) ≤ totalCap M I C' := by
  refine Int.le_trans (tally_mono (g:=fun w => tally I (fun i => loss M (C' i) (F w)))
    (fun w _ => Int.min_le_left _ _)) ?_
  rw [tally_swap (fun w i => loss M (C' i) (F w))]
  exact tally_mono (fun i _ => v.charged M (C' i))

theorem branchCap.save (v : Separate W F) (g : Separate W G)
    (cc : ∀ i, i ∈ I → Conn M (C' i) ∧ 0 < M (C' i))
    (miss : Disj (joined G W) P) (slots : d ≤ n I - n (T \ P)) :
    tally W (fun w => branchCap M I C' T (F w) (G w)) ≤ totalCap M I C' - d := by
  refine Int.le_trans (tally_mono (g:=fun w =>
    tally I (fun i => lessOne M (C' i) (F w)) + n (G w ∩ T))
    (fun w _ => Int.min_le_right _ _)) ?_
  rw [tally_add (fun w => tally I (fun i => lessOne M (C' i) (F w))) (fun w => n (G w ∩ T)),
    tally_swap (fun w i => lessOne M (C' i) (F w)),g.join_count]
  have own := n_mono (show joined G W ∩ T ⊆ T \ P by sets)
  have b := tally_mono (X:=I)
    (fun i m => v.discount (cc i m).1 (cc i m).2)
  rw [tally_minus (fun i => M (C' i))] at b
  unfold totalCap
  omega


theorem branchCap.monotone (M : Mat α) (I : S α) (C' : α → S α)
    (s : A ⊆ B) (X Y : S α) :
    branchCap M I C' A X Y ≤ branchCap M I C' B X Y := by
  have := n_mono (show Y ∩ A ⊆ Y ∩ B by sets)
  unfold branchCap
  omega

/-- An assignment bounded on every branch. Count only the slots taken
by marks in this particular assignment. -/
structure Counted (M : Mat α) (I : S α) (C' : α → S α)
    (R : S α) (F G : α → S α) (S' J : S α) : Prop where
  card : n J ≤ totalCap M I C'
  bound : ∀ w, w ∈ R → n (G w ∩ J) ≤ branchCap M I C' (S' ∩ J) (F w) (G w)

variable {S' : S α}

theorem Counted.empty (M : Mat α) (C' : α → S α) (R : S α)
    (F G : α → S α) (S' : S α) : Counted M ∅ C' R F G S' ∅ := by
  refine ⟨by rw [n_zero,totalCap,tally_nil]; omega,?_⟩
  intro w _
  have z (X : S α) : X ∩ ∅ = ∅ := by sets
  simp only [branchCap,tally_nil,z,n_zero,Int.add_zero,Int.min_self,Int.le_refl]

theorem Counted.more (a : Counted M (I \ {i}) C' R F G S' J) (m : i ∈ I)
    (o : Forest R F G) (dj : Disj T J) (va : Share M (C' i) T F)
    (p : n T = M (C' i) → Hit T S') :
    Counted M I C' R F G S' (T ∪ J) := by
  have z := a.card
  unfold totalCap at z
  refine ⟨by have := va.count; rw [dj.add,totalCap,tally_erase m]; omega,?_⟩
  intro w u
  have l := a.bound w u
  have r := Int.le_trans (n_mono (show G w ∩ T ⊆ below T F (F w) from
      fun _ t => ⟨t.2,o.labels u t.1⟩)) (va _)
  have t : n (G w ∩ T) ≤ M (C' i)-1+n (G w ∩ (S' ∩ T)) := by
    have full := va.count
    by_cases low : n T < M (C' i)
    · have := n_mono (show G w ∩ T ⊆ T by sets)
      have := n_nonneg (G w ∩ (S' ∩ T))
      omega
    obtain ⟨k,tk,hk⟩ := p (by omega)
    by_cases y : k ∈ G w
    · have := n_pos (nonempty_of (show k ∈ G w ∩ (S' ∩ T) from ⟨y,hk,tk⟩))
      have := n_mono (show G w ∩ T ⊆ T by sets)
      omega
    have := n_mono (show G w ∩ T ⊆ T \ {k} by sets)
    rw [n_erase tk] at this
    have := n_nonneg (G w ∩ (S' ∩ T))
    omega
  have e : n (G w ∩ (T ∪ J)) = n (G w ∩ T) + n (G w ∩ J) := by
    rw [← (dj.shrink (show G w ∩ T ⊆ T by sets) (show G w ∩ J ⊆ J by sets)).add,
      show G w ∩ T ∪ (G w ∩ J) = G w ∩ (T ∪ J) by sets]
  have f : n (G w ∩ (S' ∩ (T ∪ J))) = n (G w ∩ (S' ∩ T)) + n (G w ∩ (S' ∩ J)) := by
    rw [← (dj.shrink (show G w ∩ (S' ∩ T) ⊆ T by sets) (show G w ∩ (S' ∩ J) ⊆ J by sets)).add,
      show G w ∩ (S' ∩ T) ∪ (G w ∩ (S' ∩ J)) = G w ∩ (S' ∩ (T ∪ J)) by sets]
  have := n_nonneg (G w ∩ (S' ∩ T))
  unfold branchCap at l ⊢
  rw [tally_erase m,tally_erase m (fun k => lessOne M (C' k) (F w)),e,f,lessOne]
  omega

omit [Ground α] in
theorem Forest.family (f : Forest R F G) : Lam R F := by
  intro i m j l h
  rcases f.cmp m l h with v|v
  · exact Or.inl (f.labels l v)
  exact Or.inr (f.labels m v)

theorem Share.eqOn (v : Share M E R F) (e : EqOn M N E) : Share N E R F := by
  intro Y
  have w := v Y
  unfold loss at *
  rwa [e (sub_refl E),e (sub_sd E Y)] at w

/-- A component assigned fewer than its private rank of edges already
saves one slot. Only fully assigned components need a first mark. -/
theorem count_marks {I U T : S α}
    (f : Forest R F G) (sh : Short V R F t)
    (pr : Share N U T F) (s : T ⊆ R) (u : U ⊆ V) (a : A ⊆ U)
    (dj : Separate I C') (present : joined C' I ⊆ U)
    (base : Disj A (joined C' I))
    (pay : ∀ i, i ∈ I → Pays M (C' i) R F G t S')
    (fixed : ∀ i, i ∈ I → ∀ B, A ⊆ B → B ⊆ V → Disj B (C' i) →
      EqOn (N ／ B) M (C' i)) :
    ∃ J, J ⊆ T ∧ Share N (U \ joined C' I) (T \ J) F ∧
      N U - N (U \ joined C' I) = totalCap M I C' ∧
      Counted M I C' R F G S' J := by
  by_cases e : I = ∅
  · subst I
    exact ⟨∅,empty_sub _,by rw [join_nil,sd_empty,sd_empty]; exact pr,
      by rw [join_nil,sd_empty,totalCap,tally_nil]; omega,Counted.empty _ _ _ _ _ _⟩
  obtain ⟨i,w⟩ := nonempty.mp e
  have into := sub_trans (in_union C' w) present
  have ab : A ⊆ U \ C' i := fun _ p => ⟨a p,fun t => base p (in_union C' w t)⟩
  have hi := sub_trans (sub_sd U (C' i)) u
  obtain ⟨D,h,d,r⟩ := split_shares (f.family.sub s)
    (fun X => Int.le_trans (pr X) (split_loss N (sub_sd U (C' i)) X))
  rw [show U \ (U \ C' i) = C' i by sets] at r
  have z := fixed i w _ ab hi (sd_disj _ _)
  have val : Share M (C' i) (T \ D) F := r.eqOn z
  have t := sub_trans (sub_sd T D) s
  have hit : n (T \ D) = M (C' i) → Hit (T \ D) S' := fun e =>
    (pay i w).hit f t ⟨f.family.sub t,e,val⟩ (sub_trans into u) sh
  have sub := sub_sd I {i}
  have off := dj.rest w
  have vis := sub_trans (join_sub C' sub) present
  have left : joined C' (I \ {i}) ⊆ U \ C' i := by sets
  obtain ⟨L,ul,new,sz,ct⟩ := count_marks f sh d (sub_trans h s) hi ab (dj.sub sub) left
    (base.shrink (sub_refl _) (join_sub C' sub)) (fun j x => pay j (sub x))
    (fun j x => fixed j (sub x))
  refine ⟨(T \ D) ∪ L,un_sub (sub_sd _ _) (sub_trans ul h),?_,?_,?_⟩
  · rw [show T \ (T \ D ∪ L) = D \ L by sets]
    rw [show (U \ C' i) \ joined C' (I \ {i}) = U \ (joined C' (I \ {i}) ∪ C' i) by sets,
      ← join_insert,split_one w] at new
    exact new
  · have lift := z (sub_refl (C' i))
    rw [con_r,split_un into] at lift
    rw [show (U \ C' i) \ joined C' (I \ {i}) = U \ (joined C' (I \ {i}) ∪ C' i) by sets,
      ← join_insert,split_one w] at sz
    unfold totalCap at sz ⊢
    rw [tally_erase w]
    omega
  exact ct.more w f (by sets) val hit
termination_by (n I).toNat
decreasing_by rw [n_erase w]; have := n_pos e; omega


end Depth.Oracle
