/-
Fundamental exchanges build a graph on all labels. Deleting basis
vertices from it certifies a direct sum after contracting them.
-/
import Reach
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {a : Link α} {i y z : α}

def near (a : Link α) (E : S α) (i : α) : S α := fun y => y ∈ E ∧ a i y = true

def neighbors (a : Link α) (xs : List α) (i : α) : List α := xs.filter (a i)

theorem labels_near : labels (neighbors a xs i) = near a (labels xs) i :=
  s_ext.mpr fun _ => List.mem_filter

theorem near_iff : x ∈ near a E i ↔ x ∈ E ∧ a i x = true := Iff.rfl

variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}


structure Graph (M : Mat α) (E D : S α) (a : Link α) : Prop where
  basis : Basis M E D
  sym : ∀ x y, a x y = true → a y x = true
  across : ∀ x y, a x y = true → (x ∉ D ∧ y ∈ D) ∨ (y ∉ D ∧ x ∈ D)
  fund : ∀ i, i ∈ E → i ∉ D → Fund M D i (near a E i ∪ {i})

theorem Graph.near_basis (g : Graph M E D a) (p : i ∉ D) : near a E i ⊆ D := by
  intro y m
  exact ((g.across i y m.2).resolve_right fun h => p h.2).2

theorem Graph.spans (g : Graph M E D a) (p : i ∈ E) (q : i ∉ D) :
    M (near a E i ∪ {i}) = M (near a E i) := by
  have v := g.fund i p q
  have m := v.circ.span v.mem
  rw [show (near a E i ∪ {i}) \ {i} = near a E i by have := g.near_basis q; sets] at m
  exact m.symm

theorem Graph.cover (g : Graph M E D a) (v : U ⊆ D) (p : Closed a (E \ U) X) :
    Covered M D (U ∪ X) := by
  intro i m
  by_cases b : i ∈ D
  · rw [un_of_sub' (one_sub (show i ∈ D ∩ (U ∪ X) from ⟨b,m⟩))]
  have n : i ∈ X := Or.resolve_left m fun h => b (v h)
  have f : near a E i ⊆ D ∩ (U ∪ X) := by
    intro j t
    refine ⟨g.near_basis b t,?_⟩
    by_cases h : j ∈ U
    · exact Or.inl h
    exact Or.inr (p.step n ⟨t.1,h⟩ t.2)
  exact M.span_mono f (g.spans (p.sub n).1 b)

theorem Graph.complement (g : Graph M E D a) (p : Closed a Y X) :
    Closed a Y (Y \ X) :=
  ⟨sub_sd _ _,fun i m j t h => ⟨t,fun u => m.2 (p.step u m.1 (g.sym i j h))⟩⟩

theorem Graph.skew (g : Graph M E D a) (v : U ⊆ D) (p : Closed a (E \ U) X) :
    Skew (M ／ U) (U ∪ X) (E \ X) := by
  have b := g.basis
  have e := sub_trans v b.1
  have x := p.sub
  have f := g.cover v (g.complement p)
  rw [show U ∪ ((E \ U) \ X) = E \ X by sets] at f
  have h : Basis M ((U ∪ X) ∪ (E \ X)) D := by
    rw [show (U ∪ X) ∪ (E \ X) = E by sets]
    exact b
  exact path_skew h (by sets) (g.cover v p) f

theorem Graph.summ (g : Graph M E D a) (p : Closed a E X) : Summ M E X := by
  have v := g.skew (empty_sub _) (X := X) (by rw [sd_empty]; exact p)
  rw [con_nil,empty_un] at v
  exact ⟨p.sub,v⟩

theorem Graph.common (g : Graph M E D a) (u : i ∈ E) (v : y ∈ E) (link : a i y = true) :
    ∃ Z, Z ⊆ E ∧ Circ M Z ∧ i ∈ Z ∧ y ∈ Z := by
  rcases g.across i y link with ⟨h,_⟩|⟨h,_⟩
  · have f := g.fund i u h
    exact ⟨_,sub_trans f.sub (un_sub g.basis.1 (one_sub u)),f.circ,f.mem,Or.inl ⟨v,link⟩⟩
  · have f := g.fund y v h
    exact ⟨_,sub_trans f.sub (un_sub g.basis.1 (one_sub v)),f.circ,
      Or.inl ⟨u,g.sym i y link⟩,f.mem⟩

theorem Graph.closed (g : Graph M E D a) (v : Summ M E X) : Closed a E X := by
  refine ⟨v.1,?_⟩
  intro i m j n e
  obtain ⟨Z,s,c,u,w⟩ := g.common (v.1 m) n e
  exact Components.inside c.conn s v ⟨i,u,m⟩ w

theorem Graph.component [DecidableEq α] (g : Graph M (labels xs) D a) (nd : xs.Nodup)
    (m : i ∈ labels xs) : Comp M (labels xs) (labels (block a xs i)) := by
  obtain ⟨C,x,c⟩ := exists_comp M m
  have p := block_least (g.closed c.1) x
  have q := c.inside (g.summ (block_closed nd m)) ⟨i,x,block_contains m⟩
  rwa [sub_anti p q]


variable [DecidableEq α] {ds : List α}

def swaps (r : List α → Int) (ds : List α) (i x : α) : Bool :=
  !(ds.contains i) && ds.contains x && (r (i :: minus ds [x]) == (ds.length : Int))

def links (r : List α → Int) (ds : List α) (i x : α) : Bool :=
  swaps r ds i x || swaps r ds x i

omit [Ground α] in
theorem link_iff : links r ds i x = true ↔
    (i ∉ labels ds ∧ x ∈ labels ds ∧ r (i :: minus ds [x]) = (ds.length : Int)) ∨
    (x ∉ labels ds ∧ i ∈ labels ds ∧ r (x :: minus ds [i]) = (ds.length : Int)) := by
  simp [links,swaps,and_assoc]

theorem fundamental_link (a : SoundRank M E r) (b : Basis M E (labels ds)) (nd : ds.Nodup)
    (g : Fund M (labels ds) i C) (m : i ∈ E) :
    near (links r ds) E i ∪ {i} = C := by
  have q := g.out
  have bs := b.1
  have s := g.sub
  have f := g.mem
  apply s_ext.mpr
  intro x
  rw [mem_un,near_iff,link_iff]
  by_cases p : x ∈ labels ds
  · have u : Indep M ((labels ds \ {x}) ∪ {i}) ↔ x ∈ C := by
      rw [g.swap b.2.1 (one_sub p)]
      simp [hit_iff]
    have z : r (i :: minus ds [x]) = M ((labels ds \ {x}) ∪ {i}) := by
      rw [a _ (by rw [labels_cons,labels_minus,labels_single]; sets),labels_cons,
        labels_minus,labels_single]
    unfold Indep at u
    have dj : Disj (labels ds \ {x}) {i} := by sets
    rw [dj.add,n_one,n_erase p,labels_count nd,Int.sub_add_cancel] at u
    rw [z]
    have := bs p
    sets
  · sets

theorem rank_graph (a : SoundRank M E r) (b : Basis M E (labels ds)) (nd : ds.Nodup) :
    Graph M E (labels ds) (links r ds) := by
  refine ⟨b,fun x y t => link_iff.mpr (Or.symm (link_iff.mp t)),?_,?_⟩
  · intro x y h
    rcases link_iff.mp h with ⟨p,q,_⟩|⟨p,q,_⟩
    · exact Or.inl ⟨p,q⟩
    · exact Or.inr ⟨p,q⟩
  · intro i m h
    obtain ⟨C,f⟩ := fund_exists b m h
    rw [fundamental_link a b nd f m]
    exact f

def graphOf (r : List α → Int) (xs : List α) := links r (basisOf r xs)

theorem correct_graph (a : SoundRank M (labels xs) r) :
    Graph M (labels xs) (labels (basisOf r xs)) (graphOf r xs) :=
  let b := a.base (sub_refl _)
  rank_graph a b.2 b.1

def pieces (r : List α → Int) (xs : List α) (i : α) :=
  block (graphOf r xs) xs i

theorem pieces_comp (a : SoundRank M (labels xs) r) (nd : xs.Nodup) (m : i ∈ labels xs) :
    Comp M (labels xs) (labels (pieces r xs i)) :=
  (correct_graph a).component nd m

omit [Ground α] in
theorem pieces_nd (r : List α → Int) (nd : xs.Nodup) (m : i ∈ labels xs) :
    (pieces r xs i).Nodup := flood_nd nd (by rw [labels_single]; exact one_sub m)

end Depth.Oracle.Run
