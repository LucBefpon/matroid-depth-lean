/-
If one group cannot be reattached using private capacity alone, find
the earliest offending edge and, unless the edge is too deep, a
second incomparable one. All earlier edges lie on the required stem.
-/
import Journey
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {S' : S α}

theorem Forest.deeper (a : Forest R F G) (i : α) (p : i ∈ R) (q : j ∈ G i) (e : i ≠ j) :
    n (Depth.Oracle.route R G i) < n (Depth.Oracle.route R G j) := by
  have u : Depth.Oracle.route R G i ⊆ Depth.Oracle.route R G j := fun _ t => ⟨t.1,a.down t.1 t.2 q⟩
  apply n_lt u
  intro z
  have v := a.rows _ p q
  have w : j ∈ Depth.Oracle.route R G i := by rw [z]; exact ⟨v,a.self _ v⟩
  exact e (a.anti p q w.2)

def Opposes (C R : S α) (F G : α → S α) (w : α) (t d : Int) :=
  Hit C (F w) ∧ (t-d+1 ≤ n (Depth.Oracle.route R G w) ∧ 0 < d ∨
    ∃ y, y ∈ R ∧ Disj (F w) (F y) ∧ Hit C (F y))

theorem Opposes.pay (a : Opposes C R F G w t d) (old : Forest R F G) (r : w ∈ R)
    (cc : Conn M C) (depth : ∀ h, HasTree M C h → d ≤ h) :
    Pays M C R F G t (Depth.Oracle.route R G w) := by
  refine ⟨cc,?_,d,depth,?_⟩
  · by_cases z : M C = 0
    · rcases a.2 with u|⟨y,_,dj,v⟩
      · have := depth _ (tree_zero z)
        omega
      have e : Summ M C (C ∩ F w) := by
        apply (summ_iff (by sets)).mpr
        have := M.mono (show C ∩ F w ⊆ C by sets)
        have := M.mono (sub_sd C (C ∩ F w))
        omega
      have h := a.1
      have := cc.2 e (by sets)
      sets
    have := M.nonneg C
    omega
  intro i p s le
  obtain ⟨l,u,v⟩ := a.1
  refine ⟨p,?_⟩
  rcases old.cmp r p ⟨l,v,s u⟩ with q|q
  · exact q
  by_cases e : w = i
  · rw [e]; exact old.self _ p
  rcases a.2 with h|⟨y,_,dj,b⟩
  · have := old.deeper _ r q e
    omega
  obtain ⟨z,b,c⟩ := b
  exact False.elim (dj (old.labels r q (s b)) c)

theorem Pays.restrictTo (a : Pays M C R F G t S') (P : S α)
    (top : ∀ i, i ∈ P → C ⊆ F i → i ∈ Q) :
    Pays M C R F G t (Q ∪ (S' \ P)) := by
  obtain ⟨d,h,e⟩ := a.forced
  refine ⟨a.conn,a.pos,d,h,?_⟩
  intro i v b n
  by_cases p : i ∈ P
  · exact Or.inl (top _ p b)
  exact Or.inr ⟨e _ v b n,p⟩

def triggered (M : Mat α) (E V C R : S α) (F : α → S α) : S α :=
  fun i => i ∈ R ∧ border (M ／ (V \ F i)) E C ≠ 0

theorem triggered.up (c : C ⊆ E) (v : V ⊆ E)
    (a : Forest R F G) (h : i ∈ triggered M E V C R F) (r : j ∈ R) (s : i ∈ G j) :
    j ∈ triggered M E V C R F := by
  have u := a.labels r s
  have := border_anti M c (show V \ F j ⊆ V \ F i by sets) (sub_trans (sub_sd _ _) v)
  have := border_nn (M ／ (V \ F i)) c
  refine ⟨r,?_⟩
  have := h.2
  omega

theorem triggered.simple (v : Visible M N E V (E \ C)) (s : C ⊆ E)
    (va : Share N V R F) (sh : Short V R F t) (a : Forest R F G)
    (tr : HasTree (M ／ (E \ C)) C d)
    (path : Path R G (triggered M E V C R F)) (le : n (triggered M E V C R F)+d ≤ t) :
    CommonPlan M E V (E \ C) R F t := by
  have e : E \ (E \ C) = C := by sets
  apply simple_rebuild (h:=d) v va sh a path (by rwa [e]) le
  intro i p g
  rw [e]
  exact Classical.byContradiction (fun h => g ⟨p,h⟩)

def offPath (R : S α) (G : α → S α) (P : S α) (i : α) :=
  i ∈ R ∧ i ∉ P ∧ ¬P ⊆ Depth.Oracle.route R G i

structure Trigger (M : Mat α) (E V C R : S α) (F G : α → S α)
    (t h d : Int) (P : S α) (w y : α) : Prop where
  left : w ∈ triggered M E V C R F
  right : y ∈ triggered M E V C R F
  pair : t-d+1 ≤ n (Depth.Oracle.route R G w) ∧ 0 < d ∨ Disj (F w) (F y)
  path : Path R G P
  sub : P ⊆ Depth.Oracle.route R G w
  size : n P ≤ max 0 (t-h)
  extra : n (Depth.Oracle.route R G w \ P) ≤ h-d+1
  safe : ∀ i, offPath R G P i → border (M ／ (V \ F i)) E C = 0


omit [Ground α] in
theorem offPath.later (p : Path R G P) (s : P ⊆ Q) (q : Path R G Q) (o : offPath R G P i) :
    offPath R G Q i := by
  refine ⟨o.1,?_,fun h => o.2.2 (sub_trans s h)⟩
  intro a
  apply o.2.2
  intro j h
  refine ⟨q.1 (s h),?_⟩
  exact (q.2.2 _ a _ (s h)).resolve_right
    (fun e => o.2.1 (p.2.1 _ h _ o.1 e))

theorem first_obstruction (env : Scene M N E A V x R F G t)
    (fixed : Visible M N E V (E \ C)) (s : C ⊆ E)
    (tr : HasTree (M ／ (E \ C)) C d) (dt : d ≤ t) (dh : d ≤ h)
    (low : A ⊆ E \ C) (no : ¬ CommonPlan M E V A R F t) :
    ∃ P w y, Trigger M E V C R F G t h d P w y := by
  let I := triggered M E V C R F
  let bad : S α := fun i => i ∈ I ∧
    (t-d < n (route R G i) ∨ ∃ j, j ∈ I ∧ i ∉ G j ∧ j ∉ G i)
  have ir : I ⊆ R := fun _ a => a.1
  have up : ∀ i, i ∈ I → ∀ j, j ∈ R → i ∈ G j → j ∈ I :=
    fun _ a _ b c => triggered.up s env.vis.sub env.old a b c
  have ne : bad ≠ ∅ := by
    intro empty
    have avoid : ∀ i, i ∈ I → i ∉ bad := by rw [empty]; exact fun _ _ => mem_nil
    have p : Path R G I := by
      refine ⟨ir,up,?_⟩
      intro i a j b
      by_cases e : i ∈ G j
      · exact Or.inl e
      exact Or.inr (Classical.byContradiction (fun g => avoid _ a ⟨a,Or.inr ⟨j,b,e,g⟩⟩))
    apply no
    apply CommonPlan.shrink _ low fixed.base
    apply triggered.simple fixed s env.va env.sh env.old tr p
    change n I + d ≤ t
    by_cases z : I = ∅
    · rw [z,n_zero]; omega
    obtain ⟨i,e,eq⟩ := p.tip env.old z
    have b : ¬t-d < n (route R G i) := fun g => avoid _ e ⟨e,Or.inl g⟩
    rw [eq] at b
    omega
  obtain ⟨i,v⟩ := nonempty.mp ne
  obtain ⟨w,⟨r,fail⟩,first⟩ := minimize (fun j => j ∈ bad)
    (fun j => n (route R G j)) 0 (fun _ _ => n_nonneg _) _ v
  have pw := env.old.route w (env.used _ (ir r))
  have rw₀ : w ∈ route R G w := ⟨ir r,env.old.self _ (ir r)⟩
  let W := (route R G w) \ G w
  have pred : ∀ i, i ∈ W → i ∈ I ∧ i ∉ bad := by
    intro i a
    refine ⟨up w r i a.1.1 a.1.2,?_⟩
    intro b
    have e : i ≠ w := fun q => a.2 (q.symm ▸ env.old.self w (ir r))
    have := first i b
    have := env.old.deeper i a.1.1 a.1.2 e
    omega
  have p : Path R G W := pw.prev env.old rw₀
  have len : n W ≤ t-d := by
    by_cases z : W = ∅
    · rw [z,n_zero]; omega
    obtain ⟨i,e,q⟩ := p.tip env.old z
    have b := pred i e
    have no : ¬ t-d < n (route R G i) := fun u => b.2 ⟨b.1,Or.inl u⟩
    rw [q] at no; omega
  have ex : n (route R G w) = n W + 1 := pw.length env.old rw₀
  obtain ⟨P,a,b,g⟩ := p.initial env.old (d:=min (n W) (max 0 (t-h)))
    (by have := n_nonneg W; omega) (by omega)
  have sub := sub_trans b (sub_sd _ _)
  have safe : ∀ i, offPath R G P i → border (M ／ (V \ F i)) E C = 0 := by
    intro j o
    apply Classical.byContradiction
    intro nz
    have jin : j ∈ I := ⟨o.1,nz⟩
    obtain ⟨k,q,kj⟩ := not_sub o.2.2
    have u := pred k (b q)
    have m : k ∉ G j := fun e => o.2.1 (a.2.1 _ q _ o.1 e)
    have l : j ∉ G k := fun e => kj ⟨a.1 q,e⟩
    exact u.2 ⟨u.1,Or.inr ⟨j,jin,m,l⟩⟩
  have extra : n (route R G w \ P) ≤ h-d+1 := by rw [n_sd sub]; omega
  rcases fail with deep|⟨j,q,k,l⟩
  · obtain ⟨y,vy,hy⟩ := env.va.edge_hits (ir r)
    have small : route R G w ⊆ above R F {y} :=
      fun _ j => ⟨j.1,one_sub (env.old.labels j.1 j.2 hy)⟩
    refine ⟨P,w,w,r,r,Or.inl ⟨by omega,?_⟩,a,sub,by omega,extra,safe⟩
    have := Int.le_trans (n_mono small) (env.sh.2 vy)
    omega
  have dj : Disj (F w) (F j) := by
    intro y e f
    exact l ((env.old.cmp (ir r) (ir q) ⟨y,e,f⟩).resolve_left k)
  exact ⟨P,w,j,r,q,Or.inr dj,a,sub,by omega,extra,safe⟩
end Depth.Oracle
