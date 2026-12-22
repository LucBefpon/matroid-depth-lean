/-
Moving into a large connected component. The previous block meets every
nonempty union of the remaining components. Its stored exchanges bound
how often this transition can occur on a low-depth input.
-/
import Region
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {a : Link α} {i v : α} {W L : S α}
variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}


structure Trail (M : Mat α) (E D : S α) (a : Link α)
    (U W X : S α) (j : Nat) : Prop where
  base : U ⊆ D
  last : W ⊆ U
  close : Closed a (E \ U) X
  meet : j = 0 ∨ ∀ Y, Closed a X Y → Y ≠ ∅ → ∃ i, i ∈ Y ∧ ∃ w, w ∈ W ∧ a i w = true
  past : ∀ w, w ∈ W → ∀ S, S ⊆ X → Steps M E D S w (j-1)

theorem trail_zero (M : Mat α) (E D : S α) (a : Link α) : Trail M E D a ∅ ∅ E 0 :=
  ⟨empty_sub _,empty_sub _,by rw [sd_empty]; exact Closed.self _ _,Or.inl rfl,
    fun _ h => False.elim (mem_nil h)⟩

def Connector (a : Link α) (D W C : S α) (j : Nat) (i : α) :=
  i ∈ C ∧ i ∉ D ∧ (j = 0 ∨ ∃ w, w ∈ W ∧ a i w = true)

theorem Trail.has (p : Trail M E D a U W X j) (g : Graph M E D a)
    (c : Single a C) (s : Closed a X C) (b : 1 < n C) : ∃ i, Connector a D W C j i := by
  rcases p.meet with e|h
  · obtain ⟨x,xm⟩ := nonempty.mp c.nonempty
    obtain ⟨y,ym,z⟩ := c.neighbor b xm
    rcases g.across _ _ z with l|r
    · exact ⟨x,xm,l.1,Or.inl e⟩
    · exact ⟨y,ym,r.1,Or.inl e⟩
  · obtain ⟨i,m,w,t,v⟩ := h _ s c.nonempty
    have wd := p.base (p.last t)
    have no := ((g.across _ _ v).resolve_right (fun q => q.1 wd)).1
    exact ⟨i,m,no,Or.inr ⟨w,t,v⟩⟩

def jump (a : Link α) (C : S α) (i : α) := near a C i ∪ {i}

theorem Trail.bounds (p : Trail M E D a U W X j) (g : Graph M E D a)
    (cap : Cap M E k) (s : Closed a X C) (ch : Connector a D W C j i) :
    n (jump a C i) ≤ k ∧ (j : Int) < k := by
  obtain ⟨m,nd,link⟩ := ch
  have x := (p.close.sub (s.sub m)).1
  have f := g.fund i x nd
  have v := cap (sub_trans f.sub (un_sub g.basis.1 (one_sub x))) f.circ
  have sc : C ⊆ E := sub_trans s.sub (sub_trans p.close.sub (sub_sd _ _))
  have z : near a C i ⊆ near a E i ∪ {i} :=
    fun _ t => Or.inl ⟨sc t.1,t.2⟩
  have h := n_mono (un_sub z (one_sub f.mem))
  refine ⟨Int.le_trans h v,?_⟩
  by_cases start : j = 0
  · have := f.circ.pos
    omega
  obtain ⟨w,u,t⟩ := link.resolve_left start
  have fw : w ∈ near a E i ∪ {i} := Or.inl ⟨g.basis.1 (p.base (p.last u)),t⟩
  have lay : near a C i ∪ {i} ⊆ X := by
    apply sub_trans _ s.sub
    exact un_sub (fun _ t => t.1) (one_sub m)
  have run := p.past w u _ lay
  have no : i ∉ near a C i := fun b => nd ((g.across i i b.2).elim And.right And.right)
  obtain ⟨V,r,c,_,q⟩ := guide_witness g.basis run f x fw z no
  have := cap r c
  have := n_nonneg (near a C i)
  omega

theorem Trail.next (p : Trail M E D a U W X j) (g : Graph M E D a)
    (c : Single a C) (s : Closed a X C) (ch : Connector a D W C j i) :
    Trail M E D a (U ∪ near a C i) (near a C i) (C \ jump a C i) (j+1) := by
  obtain ⟨m,nd,link⟩ := ch
  have ec := p.close.chain s
  have x := (ec.sub m).1
  have h : near a C i ⊆ D := by
    intro y b
    exact ((g.across _ _ b.2).resolve_right fun z => nd z.2).2
  have n : near a C i ⊆ C := fun _ t => t.1
  have lo : jump a C i ⊆ C := un_sub n (one_sub m)
  refine ⟨un_sub p.base h,sub_right _ _,⟨?_,?_⟩,Or.inr ?_,?_⟩
  · have := ec.sub
    unfold jump
    sets
  · intro y hy z e t
    have zc := ec.step hy.1 (show z ∈ E \ U from ⟨e.1,fun w => e.2 (Or.inl w)⟩) t
    refine ⟨zc,?_⟩
    intro bad
    rcases mem_un.mp bad with q|q
    · exact e.2 (Or.inr q)
    · rw [mem_one.mp q] at t
      exact hy.2 (Or.inl ⟨hy.1,g.sym _ _ t⟩)
  · intro Y y ne
    have miss : i ∉ Y := fun t => (y.sub t).2 (Or.inr rfl)
    obtain ⟨z,t,w,b,v⟩ := c.cross (sub_trans y.sub (sub_sd _ _)) ne
      (by intro e; rw [e] at miss; contradiction)
    have gone : w ∈ jump a C i := Classical.byContradiction
      fun k => b.2 (y.step t ⟨b.1,k⟩ v)
    rcases mem_un.mp gone with q|q
    · exact ⟨z,t,w,q,v⟩
    · rw [mem_one.mp q] at v
      exact False.elim ((y.sub t).2 (Or.inl ⟨(y.sub t).1,g.sym _ _ v⟩))
  · intro w l R u
    have fr : w ∉ R := fun t => (u t).2 (Or.inl l)
    by_cases zero : j = 0
    · rw [zero]; exact .stop fr
    obtain ⟨z,t,v⟩ := link.resolve_left zero
    have f := g.fund i x nd
    have far : Disj (near a E i ∪ {i}) R := by
      intro k r a
      rcases mem_un.mp r with q|q
      · exact (u a).2 (Or.inl ⟨(u a).1,q.2⟩)
      · exact (u a).2 (Or.inr q)
    have zd : z ∈ near a E i ∪ {i} := Or.inl ⟨g.basis.1 (p.base (p.last t)),v⟩
    have wd : w ∈ near a E i ∪ {i} := Or.inl ⟨(ec.sub (n l)).1,l.2⟩
    have r : R ∪ {w} ∪ {i} ⊆ X :=
      sub_trans (un_sub (un_sub (sub_trans u (sub_sd _ _)) (one_sub (n l))) (one_sub m)) s.sub
    have e := Steps.more f x far (h l) wd zd (p.past z t _ r)
    rwa [show j-1+1 = (j+1)-1 by omega] at e

end Depth.Oracle.Run
