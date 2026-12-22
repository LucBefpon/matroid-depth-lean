/-
Safe sets shrink along a path. A component may be assigned to its last
position containing all its labels. At that position it is itself safe.
-/
import Trigger
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {C' : α → S α}

def position (F : α → S α) (P C : S α) : S α := fun i => i ∈ P ∧ C ⊆ F i

omit [Ground α] in
theorem position.sub (F : α → S α) (P C : S α) : position F P C ⊆ P := fun _ t => t.1

omit [Ground α] in
theorem position.path (q : Path R G P) (a : Forest R F G) (C : S α) :
    Path R G (position F P C) := by
  refine ⟨sub_trans (position.sub _ _ _) q.1,?_,fun i p j h => q.2.2 _ p.1 _ h.1⟩
  intro i m k h t
  exact ⟨q.2.1 i m.1 k h t,sub_trans m.2 (a.labels h t)⟩

omit [Ground α] in
theorem position.cone (s : C ⊆ V) (P : S α) (F : α → S α) :
    C ⊆ Depth.Oracle.cone V F (position F P C) := fun _ m => ⟨s m,fun _ p => p.2 m⟩

omit [Ground α] in
theorem offPath.away (a : Forest R F G) (p : Path R G P)
    (v : offPath R G P i) : Disj (cone V F P) (F i) := by
  obtain ⟨j,y,d⟩ := not_sub v.2.2
  intro x c b
  rcases a.cmp (p.1 y) v.1 ⟨x,c.2 _ y,b⟩ with u|u
  · exact v.2.1 (p.2.1 _ y _ v.1 u)
  exact d ⟨p.1 y,u⟩

omit [Ground α] in
theorem offPath.apart (a : Forest R F G) (p : Path R G P)
    (v : offPath R G P i) (s : P ⊆ route R G w) :
    Disj (F w) (F i) := by
  intro x u f
  have e : x ∈ cone (F w) F P := ⟨u,fun _ h => a.labels (s h).1 (s h).2 u⟩
  exact v.away a p e f

def quiet (M : Mat α) (E V R I P : S α) (F G C' : α → S α) : S α :=
  fun j => j ∈ I ∧ ∀ i, offPath R G P i → border (M ／ (V \ F i)) E (C' j) = 0

theorem quiet.anti (M : Mat α) (E V I : S α) (F C' : α → S α) (p : Path R G P)
    (q : Path R G Q) (s : P ⊆ Q) :
    quiet M E V R I Q F G C' ⊆ quiet M E V R I P F G C' :=
  fun _ v => ⟨v.1,fun _ z => v.2 _ (z.later p s q)⟩

theorem quiet.flat (a : Parts M E B I C') (v : V ⊆ E)
    (R P : S α) (F G : α → S α) :
    Flat (excess M B C') I (quiet M E V R I P F G C') := by
  refine ⟨fun _ t => t.1,?_⟩
  intro j m no
  apply Classical.byContradiction
  intro bad
  apply no
  refine ⟨m,?_⟩
  intro i u
  have p := a.flat (sub_trans (sub_sd V (F i)) v)
  have s : quiet M E V R I P F G C' ⊆ freeAt M E I (V \ F i) C' :=
    fun _ t => ⟨t.1,t.2 _ u⟩
  by_cases e : j ∈ freeAt M E I (V \ F i) C'
  · exact e.2
  exact False.elim (bad (a.weight.inc _ _ s p.1 _ m e (p.2 _ m e)))

theorem quiet.contains (v : V ⊆ E) (a : Forest R F G) (p : Path R G P)
    (s : C' j ⊆ V) (m : j ∈ I) :
    j ∈ quiet M E V R I (position F P (C' j)) F G C' := by
  refine ⟨m,?_⟩
  intro i u
  have dis := (u.away (V:=V) a (position.path p a (C' j))).shrink
    (position.cone s P F) (sub_refl _)
  exact border_vanish M (show C' j ⊆ V \ F i by sets) (sub_trans (sub_sd _ _) v)

theorem quiet.offender (v : V ⊆ E) (s : C' j ⊆ V) (m : j ∈ I)
    (no : j ∉ quiet M E V R I P F G C') :
    ∃ i, offPath R G P i ∧ Hit (C' j) (F i) := by
  apply Classical.byContradiction
  intro none
  apply no
  refine ⟨m,?_⟩
  intro i u
  have dj : ¬ Hit (C' j) (F i) := fun h => none ⟨i,u,h⟩
  exact border_vanish M (show C' j ⊆ V \ F i by sets) (sub_trans (sub_sd _ _) v)

variable {f : S α → Int} {H : S α}

def Supports (f : S α → Int) (I H : S α) (j : α) :=
  ∀ L, Flat f I L → j ∉ L → ¬H ⊆ L

theorem Supports.gain (a : Supports f I H j) (g : Weight f I) (s : H ⊆ I)
    (p : j ∈ I) : f (H ∪ {j}) = f H := by
  have up := g.mono _ _ (sub_left H {j}) (un_sub s (one_sub p))
  apply Int.le_antisymm _ up
  apply Int.le_of_not_gt
  intro u
  obtain ⟨L,f,v,t⟩ := g.complete s u
  exact a L f t v


/-- High representatives survive two exclusions. One exclusion is the
required child w. If a bad position occurs, the other is a flat covering
all high components safe at that first bad position. -/
theorem Trigger.filter (a : Trigger M E V (C' j) R F G t h d P w y)
    (old : Forest R F G) (v : V ⊆ E) (ps : Parts M E B I C')
    (hi : H ⊆ I) (whole : ∀ i, i ∈ H → C' i ⊆ V) :
    ∃ L K, Flat (excess M B C') I L ∧ Flat (excess M B C') I K ∧ j ∉ L ∧ j ∉ K ∧
      ∀ i, i ∈ H \ (L ∪ K) → Opposes (C' i) R F G w t d ∧
        Supports (excess M B C') I
          (H ∩ quiet M E V R I (position F P (C' i)) F G C') j := by
  let f := excess M B C'
  let bad (Q : S α) := Path R G Q ∧ Q ⊆ P ∧
    ¬Supports f I (H ∩ quiet M E V R I Q F G C') j
  let L := freeAt M E I (V \ F w) C'
  have flat : Flat f I L := ps.flat (sub_trans (sub_sd _ _) v)
  have miss : j ∉ L := fun m => a.left.2 m.2
  by_cases has : ∃ Q, bad Q
  · obtain ⟨Q,u⟩ := has
    obtain ⟨D,⟨path,sub,fail⟩,min⟩ := minimize bad n 0 (fun _ _ => n_nonneg _) Q u
    have ex : ∃ K, Flat f I K ∧ j ∉ K ∧ H ∩ quiet M E V R I D F G C' ⊆ K := by
      apply Classical.byContradiction
      intro q
      exact fail (fun K s t h => q ⟨K,s,t,h⟩)
    obtain ⟨K,g,notin,e⟩ := ex
    refine ⟨L,K,flat,g,miss,notin,?_⟩
    rintro i ⟨m,z⟩
    have hit := freeAt.hit M v (hi m) (whole _ m) (fun b => z (Or.inl b))
    have no : i ∉ quiet M E V R I D F G C' := fun t => z (Or.inr (e ⟨m,t⟩))
    obtain ⟨k,off,b⟩ := quiet.offender v (whole _ m) (hi m) no
    refine ⟨⟨hit,Or.inr ⟨k,off.1,off.apart old path (sub_trans sub a.sub),b⟩⟩,?_⟩
    have pos := position.path a.path old (C' i)
    have s := position.sub F P (C' i)
    have before : ¬ D ⊆ position F P (C' i) := fun u =>
      no (quiet.anti M E V I F C' path pos u (quiet.contains v old a.path (whole i m) (hi m)))
    have lt := n_lt ((pos.line path a.path s sub).resolve_right before)
      (by intro k; exact before (by rw [k]; exact sub_refl _))
    apply Classical.byContradiction
    intro z
    have := min _ ⟨pos,s,z⟩
    omega
  let K := freeAt M E I (V \ F y) C'
  have g : Flat f I K := ps.flat (sub_trans (sub_sd _ _) v)
  have notin : j ∉ K := fun m => a.right.2 m.2
  refine ⟨L,K,flat,g,miss,notin,?_⟩
  rintro i ⟨m,z⟩
  have hit := freeAt.hit M v (hi m) (whole _ m) (fun b => z (Or.inl b))
  have hit' := freeAt.hit M v (hi m) (whole _ m) (fun b => z (Or.inr b))
  refine ⟨⟨hit,a.pair.imp_right (fun dj => ⟨y,a.right.1,dj,hit'⟩)⟩,?_⟩
  apply Classical.byContradiction
  intro q
  exact has ⟨_,position.path a.path old _,position.sub F P _,q⟩

end Depth.Oracle
