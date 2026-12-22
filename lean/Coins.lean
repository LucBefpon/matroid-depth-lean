/-
Queries on a hidden fundamental graph. Additivity can be tested at
the unions and then used on every subpair. A single failure requires
an actual column with neighbours on both sides.
-/
import Duality
import Seeds
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


def measureRows (M : Mat α) (D B : S α) := opposite (M ／ B) D

theorem measureRows.rank (b : Basis M E D) (s : B ⊆ E) (a : A ⊆ D) :
    measureRows M D B A = M ((D \ A) ∪ B) - n (D \ A) := by
  unfold measureRows
  rw [opposite_rank _ a,con_r,con_r,n_sd a,un_comm B (D \ A)]
  have u := M.mono (sub_right B D)
  have v := M.mono (un_sub s b.1)
  have := b.2.2
  have := b.size
  omega

theorem Fund.avoids (f : Fund M D i C) (ind : Indep M D)
    (s : A ⊆ D) (q : ¬Hit A C) : M ((D \ A) ∪ {i}) = M (D \ A) := by
  have u : ¬Indep M ((D \ A) ∪ {i}) := mt (f.swap ind s).mp q
  have := M.mono (sub_left (D \ A) {i})
  exact Int.le_antisymm (Int.le_of_not_gt (fun h => u ((ind.sub (sub_sd D A)).augment h))) this

theorem measureRows.miss (b : Basis M E D) (s : B ⊆ E \ D)
    (fund : ∀ i, i ∈ B → Fund M D i (F i))
    (a : A ⊆ D) :
    measureRows M D B A = 0 ↔ ¬Hit A (joined F B) := by
  have v := b.2.1.sub (sub_sd D A)
  unfold Indep at v
  rw [measureRows.rank b (sub_trans s (sub_sd _ _)) a]
  constructor
  · rintro low ⟨x,p,t⟩
    obtain ⟨i,u,j⟩ := mem_join.mp t
    have q := (fund i u).swap b.2.1 a |>.mpr ⟨x,p,j⟩
    have h := M.mono (show (D \ A) ∪ {i} ⊆ (D \ A) ∪ B by sets)
    have g := (s u).2
    unfold Indep at q
    rw [(show Disj (D \ A) {i} by sets).add,n_one] at q
    omega
  intro u
  have c : M ((D \ A) ∪ B) = M (D \ A) := by
    apply covered_by (sub_left _ _)
    intro i m
    rcases m with p|p
    · rw [un_of_sub' (one_sub (show i ∈ D \ A from p))]
    apply (fund i p).avoids b.2.1 a
    rintro ⟨x,v,z⟩
    exact u ⟨x,v,i,p,z⟩
  omega

def Reads (M : Mat α) (W A : S α) := ∀ X, X ⊆ A → M X = n (X ∩ W)

theorem measureRows.single (b : Basis M E D) (s : B ⊆ E \ D)
    (fund : ∀ i, i ∈ B → Fund M D i (F i)) (a : x ∈ D) :
    Reads (measureRows M D B) (joined F B) {x} := by
  intro X sx
  by_cases e : Hit X (joined F B)
  · have pos := mt (measureRows.miss b s fund (sub_trans sx (one_sub a))).mp
      (show ¬¬Hit X (joined F B) from fun k => k e)
    have := (measureRows M D B).nonneg X
    have := (measureRows M D B).card X
    have lim := n_mono sx
    have le := n_mono (show X ∩ joined F B ⊆ X by sets)
    have p := n_pos (show X ∩ joined F B ≠ ∅ by sets)
    rw [n_one] at lim
    omega
  rw [(measureRows.miss b s fund (sub_trans sx (one_sub a))).mpr e,
    show X ∩ joined F B = ∅ by sets,n_zero]

theorem Reads.pair (d : Disj U V) (g : Skew M U V)
    (a : A ⊆ U) (b : B ⊆ V) (p : Reads M W A) (q : Reads M W B) :
    Reads M W (A ∪ B) := by
  intro X s
  have u : X ∩ A ⊆ A := by sets
  have v : X ∩ B ⊆ B := by sets
  have t := g.sub (sub_trans u a) (sub_trans v b)
  unfold Skew at t
  rw [show (X ∩ A) ∪ (X ∩ B) = X by sets,p _ u,q _ v] at t
  rw [t,← (show Disj (X ∩ A ∩ W) (X ∩ B ∩ W) by sets).add,
    show (X ∩ A ∩ W) ∪ (X ∩ B ∩ W) = X ∩ W by sets]

theorem measureRows.failed (b : Basis M E D) (s : B ⊆ E \ D)
    (fund : ∀ i, i ∈ B → Fund M D i (F i))
    (a : U ⊆ D) (c : V ⊆ D)
    (failure : ¬Skew (measureRows M D B) U V) :
    ∃ i, i ∈ B ∧ Hit U (F i) ∧ Hit V (F i) := by
  apply Classical.byContradiction
  intro h
  let J : S α := fun i => i ∈ B ∧ ¬Hit V (F i)
  have j : J ⊆ B := fun _ e => e.1
  have left : M ((D \ V) ∪ J) = M (D \ V) := by
    apply covered_by (sub_left _ _)
    intro i m
    rcases m with p|p
    · rw [un_of_sub' (one_sub (show i ∈ D \ V from p))]
    exact (fund i p.1).avoids b.2.1 c p.2
  have right : M ((D \ U) ∪ B) = M ((D \ U) ∪ J) := by
    apply covered_by (show (D \ U) ∪ J ⊆ (D \ U) ∪ B by sets)
    intro i m
    by_cases e : i ∈ (D \ U) ∪ J
    · rw [un_of_sub' (one_sub e)]
    have p : i ∈ B := by sets
    have o : Hit V (F i) := Classical.byContradiction fun t => e (Or.inr ⟨p,t⟩)
    exact M.span_mono (sub_left _ _) ((fund i p).avoids b.2.1 a
      (fun z => h ⟨i,p,z,o⟩))
  apply failure
  apply Int.le_antisymm ((measureRows M D B).subadd U V)
  have bd : B ⊆ E := sub_trans s (sub_sd _ _)
  have e : U ∪ V ⊆ D := un_sub a c
  rw [measureRows.rank b bd a,measureRows.rank b bd c,measureRows.rank b bd e]
  let O := D \ (U ∪ V)
  have l := con_anti M (show O ⊆ D \ U by unfold O; sets) J
  have r := con_anti M (show O ∪ J ⊆ (D \ V) ∪ J by unfold O; sets) B
  rw [con_r,con_r,show (D \ V) ∪ J ∪ B = (D \ V) ∪ B by sets,
    show O ∪ J ∪ B = O ∪ B by sets,left] at r
  rw [con_r,con_r,← right] at l
  have u := b.2.1.sub (sub_sd D U)
  have v := b.2.1.sub (sub_sd D V)
  have f := b.2.1.sub (sub_sd D (U ∪ V))
  unfold Indep at *
  unfold O at *
  omega
theorem Basis.row_minor (b : Basis M E D) (a : A ⊆ D) (q : B ⊆ E) :
    Basis (M ／ (D \ A)) (A ∪ B) A := by
  have h := b.2.1.sub (sub_sd D A)
  have l := M.mono (sub_left D B)
  have r := M.mono (un_sub b.1 q)
  have := b.2.2
  have := b.size
  refine ⟨sub_left _ _,?_,?_⟩
  · unfold Indep at *
    rw [con_r,split_un a,n_sd a] at *
    omega
  rw [con_r,con_r,split_un a,show (D \ A) ∪ (A ∪ B) = D ∪ B by sets]
  omega

theorem measureRows.rectangle (b : Basis M E D) (a : A ⊆ D) (q : B ⊆ E)
    (u : U ⊆ A) :
    measureRows (M ／ (D \ A)) A B U = measureRows M D B U := by
  rw [measureRows.rank (Basis.row_minor b a q) (sub_right _ _) u,
    measureRows.rank b q (sub_trans u a),con_r,
    show D \ A ∪ (A \ U ∪ B) = D \ U ∪ B by sets,b.2.1.sub (sub_sd _ _),
    n_sd a,n_sd u,n_sd (sub_trans u a)]
  omega

def Straddles (P : S α × S α) (R : S α) := Hit P.1 R ∧ Hit P.2 R

def SeparateTests (P Q : S α × S α) :=
  ∀ x y : α, ¬(Straddles P ({x} ∪ {y}) ∧ Straddles Q ({x} ∪ {y}))

def FailureOn (M : Mat α) (D X Y : S α) (P : S α × S α) :=
  P.1 ⊆ X ∧ P.2 ⊆ X ∧ Disj P.1 P.2 ∧ ∃ B, B ⊆ Y ∧ ¬Skew (measureRows M D B) P.1 P.2

def RowEdge (F : α → S α) (X Y A : S α) :=
  ∃ (x y z : α), x ∈ X ∧ y ∈ X ∧ x ≠ y ∧ z ∈ Y ∧ x ∈ F z ∧ y ∈ F z ∧ A = {x} ∪ {y}

theorem distinct_charges (b : Basis M E D) (a : X ⊆ D) (s : Y ⊆ E \ D)
    (fund : ∀ i, i ∈ Y → Fund M D i (F i))
    (cuts : List (S α × S α)) (fresh : cuts.Pairwise SeparateTests)
    (bad : ∀ P, P ∈ cuts → FailureOn M D X Y P) :
    ∃ edges : List (S α), edges.Nodup ∧ edges.length = cuts.length ∧
      ∀ A, A ∈ edges → RowEdge F X Y A ∧ ∃ P, P ∈ cuts ∧ Straddles P A := by
  induction cuts with
  | nil => exact ⟨[],List.nodup_nil,rfl,by simp⟩
  | cons P cuts ih =>
    obtain ⟨o,t⟩ := List.pairwise_cons.mp fresh
    obtain ⟨edges,nodup,len,prop⟩ := ih t (fun Q q => bad Q (List.mem_cons_of_mem P q))
    obtain ⟨l,r,d,B,c,fail⟩ := bad P (List.mem_cons_self)
    obtain ⟨i,p,⟨x,u,v⟩,⟨y,g,h⟩⟩ :=
      measureRows.failed b (sub_trans c s) (fun i q => fund i (c q))
        (sub_trans l a) (sub_trans r a) fail
    have z : Straddles P ({x} ∪ {y}) := ⟨⟨x,u,Or.inl rfl⟩,⟨y,g,Or.inr rfl⟩⟩
    refine ⟨({x} ∪ {y}) :: edges,List.nodup_cons.mpr ⟨?_,nodup⟩,by simp [len],?_⟩
    · intro w
      obtain ⟨_,Q,q,j⟩ := prop _ w
      exact o Q q x y ⟨z,j⟩
    intro A t
    rcases List.mem_cons.mp t with eq|m
    · subst A
      exact ⟨⟨x,y,i,l u,r g,fun eq => d u (eq.symm ▸ g),c p,v,h,rfl⟩,P,List.mem_cons_self,z⟩
    obtain ⟨e,Q,q,j⟩ := prop A m
    exact ⟨e,Q,List.mem_cons_of_mem P q,j⟩

theorem failure_count (b : Basis M E D) (a : X ⊆ D) (s : Y ⊆ E \ D)
    (fund : ∀ i, i ∈ Y → Fund M D i (F i))
    (cuts : List (S α × S α)) (fresh : cuts.Pairwise SeparateTests)
    (bad : ∀ P, P ∈ cuts → FailureOn M D X Y P)
    (graph : List (S α)) (all : ∀ A, RowEdge F X Y A → A ∈ graph) :
    cuts.length ≤ graph.length := by
  obtain ⟨edges,nodup,len,prop⟩ := distinct_charges b a s fund cuts fresh bad
  rw [← len]
  exact nodup.length_le_of_subset (fun {_} p => all _ (prop _ p).1)
end Depth.Oracle
