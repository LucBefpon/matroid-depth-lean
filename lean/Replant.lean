/-
Erase some old edges and reattach a private tree. For a surviving
old branch test only the number of retained descendants in its
original order. Equal scopes after the move need no extra hypothesis.
-/
import Forest
import Tally
import Binary
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {D' : α → S α}

/-- B is the fixed exterior of the moving group, Q is the attachment path. -/
def shift (E B Q : S α) (F : α → S α) :=
  grow (fun i => F i ∩ B) Q (E \ B)

open Classical in
noncomputable def quotaAt (M N : Mat α) (E V B Q : S α) (F : α → S α) (i : α) :=
  roomBound M N E V (E \ shift E B Q F i) - if i ∈ Q then M E - M B else 0

omit [Ground α] in
theorem shift_in (b : B ⊆ E) (q : i ∈ Q) :
    E \ shift E B Q F i = B \ F i := by unfold shift; growth

omit [Ground α] in
theorem shift_out (q : i ∉ Q) :
    shift E B Q F i = B ∩ F i := by unfold shift; growth

omit [Ground α] in
theorem Forest.shift_le (a : Forest R F G) (p : Path R G Q) (e : i ∈ R) (z : j ∈ G i) :
    shift E B Q F j ⊆ shift E B Q F i := by
  have u := a.labels e z
  have v : j ∈ Q → i ∈ Q := fun q => p.2.1 _ q _ e z
  unfold shift; growth

omit [Ground α] in
theorem Forest.shift_cmp (a : Forest R F G) (p : Path R G Q) (e : i ∈ R) (f : j ∈ R)
    (s : Hit (shift E B Q F i) (shift E B Q F j)) : i ∈ G j ∨ j ∈ G i := by
  by_cases h : Hit (F i) (F j)
  · exact a.cmp e f h
  unfold shift at s
  exact p.2.2 _ (by growth) _ (by growth)


/-- e is the original number of edges, including zero in the empty tree.
The output has gained exactly the local rank increase. -/
structure RoomPlan (M N : Mat α) (E V U : S α) (G : α → S α) (t e : Int) : Prop where
  lam : Lam U G
  fit : ∀ i, i ∈ U → G i ⊆ E
  size : n U = e + (M E - M V)
  test : ∀ i, i ∈ U → n (below U G (G i)) ≤ roomBound M N E V (E \ G i)
  short : Short E U G t

def CommonPlan (M : Mat α) (E V A R : S α) (F : α → S α) (t : Int) :=
  ∃ U G, ∀ N, Visible M N E V A → Share N V R F → RoomPlan M N E V U G t (n R)

theorem RoomPlan.full (p : RoomPlan M N E V U G t d) (c : d = N V) :
    RoomTree M N E V U G t :=
  ⟨p.lam,p.fit,by have := p.size; omega,p.test,p.short⟩

theorem CommonPlan.shrink (c : CommonPlan M E V B R F t) (u : A ⊆ B) (s : B ⊆ V) :
    CommonPlan M E V A R F t := by
  obtain ⟨U,G,p⟩ := c
  exact ⟨U,G,fun N v => p N (v.bigger u s)⟩

theorem CommonPlan.full (c : CommonPlan M E V A R F t) : CommonTree M E V A R F t := by
  obtain ⟨U,G,p⟩ := c
  exact ⟨U,G,fun N v w => (p N v w.share).full w.size⟩

/-- If there are too few edges to erase, keep the required number
of edges from the private tree alone, always attaching at the root. -/
theorem private_plan (hi : B ⊆ V) (ve : V ⊆ E) (lo : A ⊆ B)
    (tr : HasTree (M ／ B) (E \ B) t) (small : n R ≤ (M ／ B) V) :
    CommonPlan M E V A R F t := by
  obtain ⟨U,G,v,sh,fit⟩ := tr.trim
  have bs := sub_trans hi ve
  have size := v.size
  rw [con_r,split_un' bs] at size
  rw [con_r,un_of_sub hi] at small
  obtain ⟨P,s,c⟩ := subset_size U (n R + (M E - M V))
    (Int.add_nonneg (n_nonneg _) (Int.sub_nonneg_of_le (M.mono ve))) (by omega)
  refine ⟨P,G,?_⟩
  intro N vis _
  refine ⟨v.lam.sub s,fun _ p => sub_trans (fit _ (s p)) (sub_sd _ _),
     c,?_,?_⟩
  · intro i p
    have q := fit _ (s p)
    have b := Int.le_trans (n_mono (below_sub s G (G i))) (v.share _)
    unfold loss at b
    rw [con_r,con_r,split_un' bs,show B ∪ ((E \ B) \ G i) = E \ G i by sets] at b
    rw [vis.full (sub_trans lo (show B ⊆ E \ G i by sets))]
    omega
  refine ⟨sh.1,?_⟩
  intro i p
  by_cases k : i ∈ B
  · have empty : above P G {i} = ∅ := by
      apply s_ext.mpr
      intro j
      refine ⟨fun w => ?_,fun w => False.elim w⟩
      exact False.elim ((fit j (s w.1) (w.2 rfl)).2 k)
    rw [empty,n_zero]
    exact sh.1
  exact (sh.sub (sub_refl _) s).2 ⟨p,k⟩

structure Retained (M N : Mat α) (E V B R P Q : S α) (F G : α → S α) : Prop where
  vis : Visible M N E V B
  old : Forest R F G
  path : Path R G Q
  sub : P ⊆ R
  count : n P = n R - (M ／ B) V
  cap : n P ≤ N B
  bound : ∀ i, i ∈ P → n (G i ∩ P) ≤ quotaAt M N E V B Q F i

theorem Retained.nonempty (a : Retained M N E V B R P Q F G) (p : i ∈ P) :
    shift E B Q F i ≠ ∅ := by
  have v := a.bound i p
  have hi := n_pos (nonempty_of (show i ∈ G i ∩ P from ⟨a.old.self _ (a.sub p),p⟩))
  intro eq
  unfold quotaAt at v
  rw [eq,sd_empty] at v
  have := a.vis.allow E
  have := M.mono (sub_trans a.vis.base a.vis.sub)
  split at v <;> omega

theorem Retained.upper (a : Retained M N E V B R P Q F G)
    (p : i ∈ P) :
    n (below P (shift E B Q F) (shift E B Q F i)) ≤ quotaAt M N E V B Q F i := by
  let f := shift E B Q F
  obtain ⟨j,⟨m,eq⟩,top⟩ := maximize (fun j => j ∈ P ∧ f j = f i)
    (fun j => n (G j)) (n R) (fun _ t => n_mono (a.old.rows _ (a.sub t.1))) i ⟨p,rfl⟩
  have inG : below P f (f i) ⊆ G j ∩ P := by
    rintro k ⟨u,t⟩
    refine ⟨?_,u⟩
    by_cases e : k = j
    · subst k; exact a.old.self _ (a.sub m)
    obtain ⟨z,h⟩ := Depth.nonempty.mp (a.nonempty u)
    have cmp := a.old.shift_cmp a.path (a.sub u) (a.sub m) (E:=E) (B:=B)
      ⟨z,h,show z ∈ f j by rw [eq]; exact t h⟩
    rcases cmp with r|r
    · exact r
    have two : f k = f i := sub_anti t (by rw [← eq]; exact a.old.shift_le a.path (a.sub u) r)
    have := top k ⟨u,two⟩
    have := a.old.nested (a.sub u) r e
    omega
  have y := a.bound j m
  unfold quotaAt at y ⊢
  unfold f at eq
  rw [eq] at y
  have le := n_mono inG
  have gap := M.mono (sub_trans a.vis.base a.vis.sub)
  by_cases c : i ∈ Q
  · have d : j ∈ Q := a.path.2.1 _ c _ (a.sub m) (inG ⟨p,sub_refl _⟩).1
    simp only [c,d,↓reduceIte] at y ⊢
    exact Int.le_trans le y
  unfold f at le
  simp only [c,↓reduceIte]
  split at y <;> omega


/-- Reuse arbitrary free names for the new edges, even when the old
names belonged to the group of moving labels. -/
noncomputable def plant (E B P Q : S α) (F D' : α → S α) :=
  graft P (Q ∩ P) (E \ B) (fun i => F i ∩ B) D'

omit [Ground α] in
theorem plant_old (p : i ∈ P) : plant E B P Q F D' i = shift E B Q F i := by
  unfold plant shift
  rw [graft_left p]
  growth

omit [Ground α] in
theorem plant_new (p : i ∉ P) : plant E B P Q F D' i = D' i :=
  graft_right p _ _ _ _

theorem Retained.lam (a : Retained M N E V B R P Q F G)
    (dj : Disj P U) (fit : ∀ i, i ∈ U → D' i ⊆ E \ B) (l : Lam U D') :
    Lam (P ∪ U) (plant E B P Q F D') := by
  have mix : ∀ i, i ∈ P → ∀ j, j ∈ U → Hit (shift E B Q F i) (D' j) →
      D' j ⊆ shift E B Q F i := by
    intro i _ j p h
    have f := fit j p
    unfold shift at *
    growth
  rintro i (m|m) j (p|p) z
  · rw [plant_old m,plant_old p] at z ⊢
    rcases a.old.shift_cmp a.path (a.sub m) (a.sub p) z with h|h
    · exact Or.inl (a.old.shift_le a.path (a.sub p) h)
    exact Or.inr (a.old.shift_le a.path (a.sub m) h)
  · rw [plant_old m,plant_new (fun s => dj s p)] at z ⊢
    exact Or.inr (mix _ m _ p z)
  · rw [plant_new (fun s => dj s m),plant_old p] at z ⊢
    exact Or.inl (mix _ p _ m (by sets))
  rw [plant_new (fun s => dj s m),plant_new (fun s => dj s p)] at z ⊢
  exact l m p z

theorem Retained.old_test (a : Retained M N E V B R P Q F G)
    (dj : Disj P U) (v : Valid (M ／ B) (E \ B) U D') (p : i ∈ P) :
    n (below (P ∪ U) (plant E B P Q F D') (shift E B Q F i)) ≤
      roomBound M N E V (E \ shift E B Q F i) := by
  have bs := sub_trans a.vis.base a.vis.sub
  have q := a.upper p
  have size := v.size
  rw [con_r,split_un' bs] at size
  unfold quotaAt at q
  have sub : below (P ∪ U) (plant E B P Q F D') (shift E B Q F i) ⊆
      below P (shift E B Q F) (shift E B Q F i) ∪ below U D' (shift E B Q F i) := by
    rintro j ⟨m|m,k⟩
    · rw [plant_old m] at k
      exact Or.inl ⟨m,k⟩
    rw [plant_new (fun t => dj t m)] at k
    exact Or.inr ⟨m,k⟩
  have le := Int.le_trans (n_mono sub) (n_un _ _)
  split at q
  · have := n_mono (show below U D' (shift E B Q F i) ⊆ U from fun _ w => w.1)
    omega
  · rename_i no
    have z := v.share (shift E B Q F i)
    unfold loss at z
    rw [shift_out no,show (E \ B) \ (B ∩ F i) = E \ B by sets] at z
    rw [shift_out no] at q le ⊢
    omega

theorem Retained.new_test (a : Retained M N E V B R P Q F G)
    (dj : Disj P U) (v : Valid (M ／ B) (E \ B) U D')
    (fit : X ⊆ E \ B) :
    n (below (P ∪ U) (plant E B P Q F D') X) ≤ roomBound M N E V (E \ X) := by
  by_cases has : ∃ i, i ∈ P ∧ shift E B Q F i ⊆ X
  · obtain ⟨i,m,t⟩ := has
    have eq : X = shift E B Q F i := by
      apply sub_anti _ t
      have h := a.nonempty m
      unfold shift at *
      growth
    rw [eq]
    exact a.old_test dj v m
  have sub : below (P ∪ U) (plant E B P Q F D') X ⊆ below U D' X := by
    rintro j ⟨m|m,k⟩
    · rw [plant_old m] at k
      exact False.elim (has ⟨j,m,k⟩)
    rw [plant_new (fun t => dj t m)] at k
    exact ⟨m,k⟩
  have bs := sub_trans a.vis.base a.vis.sub
  rw [a.vis.full (show B ⊆ E \ X by sets)]
  have le := Int.le_trans (n_mono sub) (v.share _)
  unfold loss at le
  rw [con_r,con_r,split_un' bs,show B ∪ ((E \ B) \ X) = E \ X by sets] at le
  omega

theorem Retained.replant (a : Retained M N E V B R P Q F G)
    (sh : Short V R F t) (space : n (Q ∩ P) + h ≤ t)
    (tree : HasTree (M ／ B) (E \ B) h) :
    ∃ U D', ∀ L, Retained M L E V B R P Q F G → RoomPlan M L E V U D' t (n R) := by
  have bs := sub_trans a.vis.base a.vis.sub
  have enough : (M ／ B) (E \ B) ≤ n (AllSet \ P) := by
    have le := n_mono (sub_all (α:=α) E)
    have k := a.vis.inc (empty_sub B) a.vis.base
    rw [M.zero,N.zero] at k
    have := M.card E
    have := a.cap
    rw [n_sd (sub_all P),con_r,split_un' bs]
    omega
  obtain ⟨U,D',s,v,y⟩ := tree.reserve enough
  let L (j : α) := D' j ∩ (E \ B)
  have valid : Valid (M ／ B) (E \ B) U L := v.trim
  have small : Short (E \ B) U L h := by
    refine ⟨y.1,?_⟩
    intro x m
    apply Int.le_trans _ (y.2 m)
    apply n_mono
    unfold L; scopes
  have dj : Disj P U := fun _ q u => (s u).2 q
  have fit : ∀ i, i ∈ U → L i ⊆ E \ B := by unfold L; intros; sets
  refine ⟨P ∪ U,plant E B P Q F L,?_⟩
  intro M' now
  refine ⟨now.lam dj fit valid.lam,?_,?_,?_,?_⟩
  · rintro i (q|q)
    · rw [plant_old q]; unfold shift; growth
    rw [plant_new (fun z => dj z q)]
    exact sub_trans (fit _ q) (sub_sd _ _)
  · rw [dj.add,now.count,valid.size,con_r,con_r,un_of_sub now.vis.base,split_un' bs]
    omega
  · rintro i (q|q)
    · rw [plant_old q]; exact now.old_test dj valid q
    rw [plant_new (fun z => dj z q)]
    exact now.new_test dj valid (fit _ q)
  have ps : Short B P (fun i => F i ∩ B) t := by
    refine ⟨sh.1,?_⟩
    intro x z
    apply Int.le_trans _ (sh.2 (a.vis.base z))
    apply n_mono
    have := a.sub
    scopes
  have tr := graft_short (sd_disj E B).sym dj (fun i _ => show F i ∩ B ⊆ B by sets)
    fit ps small space
  rw [split_un' bs] at tr
  exact tr

/-- Fix erasures by local demands before learning the hidden rank.
The forced set is D. The visible matroid N certifies feasibility of
the input, while L is quantified after choosing the output. -/
theorem rebuild_if (vis : Visible M N E V A) (va : Share N V R F) (sh : Short V R F t)
    (a : Forest R F G) (p : Path R G Q) (tr : HasTree (M ／ B) (E \ B) h)
    (low : A ⊆ B) (hi : B ⊆ V) (space : n (Q \ D) + h ≤ t)
    (cost : α → Int)
    (ok : ∀ L, Visible M L E V A → Share L V R F →
      ∀ i, i ∈ R → n (G i) - cost i ≤ quotaAt M L E V B Q F i)
    (bd : ∀ W, W ⊆ R → Separate W G →
      tally W cost + n (D \ joined G W) ≤ (M ／ B) V) :
    CommonPlan M E V A R F t := by
  have hit : ∀ i, i ∈ R → F i ≠ ∅ := by
    intro i r
    obtain ⟨x,_,v⟩ := va.edge_hits r
    exact nonempty_of v
  by_cases small : n R ≤ (M ／ B) V
  · have := n_nonneg (Q \ D)
    exact private_plan hi vis.sub low (tr.mono (by omega)) small
  have enough : (M ／ B) V ≤ n R := by omega
  let c := fun i => n (G i) - cost i
  obtain ⟨P,sub,size,quota⟩ := thin (c:=c) (A:=D) (a.lam hit) (by
    intro Y _ W s m l
    exact Int.le_trans (Int.add_le_add_right (tally_survivors m l) _) (bd W s m)) enough
  have sr := sub_trans sub (sub_sd _ _)
  have keep (L : Mat α) (v : Visible M L E V A) (w : Share L V R F) :
      Retained M L E V B R P Q F G := by
    have arm : n P ≤ L B := by
      have z := w.count
      have e := v.same low hi
      rw [con_r,un_of_sub hi] at size
      omega
    refine ⟨v.bigger low hi,a,p,sr,by omega,arm,?_⟩
    intro i q
    have limit := quota _ (sr q)
    have := n_pos (nonempty_of (show i ∈ G i ∩ P from ⟨a.self _ (sr q),q⟩))
    have k := ok L v w i (sr q)
    unfold c at limit
    omega
  have := n_mono (show Q ∩ P ⊆ Q \ D by sets)
  obtain ⟨U,L,b⟩ := (keep N vis va).replant sh (by omega) tr
  exact ⟨U,L,fun T v t => b T (keep T v t)⟩
end Depth.Oracle
