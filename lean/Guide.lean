/-
Circuit certificate from a path of support blocks. We formalize the
backwards exchanges, with an explicit set of unavailable names, so
old witnesses stay fundamental after later exchanges.
-/
import Merge
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


structure Fund (M : Mat α) (B : S α) (x : α) (C : S α) : Prop where
  circ : Circ M C
  sub : C ⊆ B ∪ {x}
  mem : x ∈ C
  out : x ∉ B

theorem fund_exists (b : Basis M E B) (a : x ∈ E) (h : x ∉ B) :
    ∃ C, Fund M B x C := by
  have d : ¬Indep M (B ∪ {x}) := by
    intro q
    have lim := M.mono (un_sub b.1 (one_sub a))
    unfold Indep at q
    rw [(show Disj B {x} by sets).add,n_one,b.size] at q
    omega
  obtain ⟨C,s,c⟩ := exists_circ d
  exact ⟨C,c,s,Classical.byContradiction (fun no => c.dep (b.2.1.sub (by sets))),h⟩

theorem Fund.only (f : Fund M B x C) (u : Indep M B)
    (c : Circ M D) (s : D ⊆ B ∪ {x}) : C = D := by
  apply f.circ.single_null c f.sub s
  have := M.mono (sub_left B {x})
  have := n_un B {x}
  rw [n_one] at this
  unfold Indep at u
  omega

theorem Fund.swap (q : Fund M B x C) (u : Indep M B) (a : A ⊆ B) :
    Indep M ((B \ A) ∪ {x}) ↔ Hit A C := by
  have s := q.sub
  have o := q.out
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    exact q.circ.dep (h.sub (by sets))
  · intro hit
    apply Classical.byContradiction
    intro no
    obtain ⟨Y,y,c⟩ := exists_circ no
    have := q.only u c (by sets)
    sets

theorem Fund.pivot (q : Fund M B i D) (b : Basis M E B) (m : i ∈ E)
    (xb : x ∈ B) (xd : x ∈ D) : Basis M E ((B \ {x}) ∪ {i}) := by
  have u := (q.swap b.2.1 (one_sub xb)).mpr ⟨x,rfl,xd⟩
  refine ⟨un_sub (sub_trans (sub_sd _ _) b.1) (one_sub m),u,?_⟩
  have z : Disj (B \ {x}) {i} := by have := q.out; sets
  rw [u,z.add,n_erase xb,n_one,b.size]
  omega

theorem eliminate_at (l : Circ M C) (r : Circ M D) (ne : C ≠ D) (a : x ∈ C) :
    ∃ A, A ⊆ (C ∪ D) \ {x} ∧ Circ M A := by
  apply exists_circ
  intro i
  have := l.two r ne
  have := M.mono (sub_sd (C ∪ D) {x})
  unfold Indep at i
  rw [n_erase (show x ∈ C ∪ D from Or.inl a)] at i
  omega

theorem fund_pivot_circuit (u : Indep M B)
    (f : Fund M B y C) (q : Fund M B i D) (h : y ≠ i)
    (xc : x ∈ C) (xd : x ∈ D)
    (r : Fund M ((B \ {x}) ∪ {i}) y A) :
    i ∈ A ∧ C \ D ⊆ A ∧ D \ C ⊆ A := by
  have c := f.sub
  have d := q.sub
  have a := r.sub
  have iy := q.out
  have yy := f.out
  have ye := f.mem
  have im := q.mem
  have ne : C ≠ A := by sets
  have keep : i ∈ A := by
    apply Classical.byContradiction
    intro z
    exact ne (f.only u r.circ (by sets))
  have diff : D ≠ A := by sets
  obtain ⟨P,s,t⟩ := eliminate_at f.circ r.circ ne ye
  have ep := q.only u t (by sets)
  obtain ⟨Q,v,w⟩ := eliminate_at q.circ r.circ diff im
  have eq := f.only u w (by sets)
  exact ⟨keep,by sets,by sets⟩


/-- Read in reverse. U contains the names reserved for later blocks.
A step uses the current connector x and introduces the preceding
connector z. Its witness D sees neither later blocks nor their labels. -/
inductive Steps (M : Mat α) (E I : S α) : S α → α → Nat → Prop
  | stop {U : S α} {x : α} (fresh : x ∉ U) : Steps M E I U x 0
  | more {U D : S α} {x i z : α} {l : Nat} (f : Fund M I i D) (a : i ∈ E)
      (far : Disj D U) (xin : x ∈ I) (xd : x ∈ D) (zd : z ∈ D)
      (next : Steps M E I (U ∪ {x} ∪ {i}) z l) : Steps M E I U x (l+1)

theorem Steps.follow {l : Nat} (walk : Steps M E I U x l) (b : Basis M E B)
    (same : ∀ i, i ∉ U → (i ∈ B ↔ i ∈ I))
    (f : Fund M B y C) (m : y ∈ E) (xc : x ∈ C)
    (ys : y ∈ P) (side : P ⊆ U) (keep : P ⊆ C) :
    ∃ V, V ⊆ E ∧ Circ M V ∧ P ⊆ V ∧ n P + (l : Int) + 1 ≤ n V := by
  induction walk generalizing B C P with
  | @stop U x fresh =>
    have h : P ∪ {x} ⊆ C := un_sub keep (one_sub xc)
    have v := n_mono h
    rw [(show Disj P {x} by sets).add,n_one] at v
    exact ⟨C,sub_trans f.sub (un_sub b.1 (one_sub m)),f.circ,keep,by omega⟩
  | @more U D x i z l w a far xin xd zd next ih =>
    have fresh := w.mem
    have no := w.out
    have u : i ∉ U := fun g => far fresh g
    have free : x ∉ U := fun g => far xd g
    have xb := (same _ free).mpr xin
    have wb : Fund M B i D := by
      refine ⟨w.circ,?_,fresh,fun e => no ((same _ u).mp e)⟩
      intro k kD
      rcases w.sub kD with e|e
      · exact Or.inl ((same _ (fun h => far kD h)).mpr e)
      · exact Or.inr e
    by_cases live : z ∈ C
    · obtain ⟨V,ve,vc,pk,nv⟩ := ih b (fun j h => same j (by sets)) f live
        (show y ∈ P ∪ {x} from Or.inl ys) (by sets) (by sets)
      rw [(show Disj P {x} by sets).add,n_one] at nv
      exact ⟨V,ve,vc,sub_trans (sub_left _ _) pk,by omega⟩
    · have ne : y ≠ i := by sets
      have bp := wb.pivot b a xb xd
      have miss : y ∉ (B \ {x}) ∪ {i} := by have := f.out; sets
      obtain ⟨A,ac⟩ := fund_exists bp m miss
      obtain ⟨mark,retain,new⟩ := fund_pivot_circuit b.2.1 f wb ne xc xd ac
      have q : ∀ j, j ∉ U ∪ {x} ∪ {i} → (j ∈ (B \ {x}) ∪ {i} ↔ j ∈ I) := by
        intro j jn
        have := same j (by sets)
        sets
      obtain ⟨V,ve,vc,pk,nv⟩ := ih bp q ac (new ⟨zd,live⟩)
        (show y ∈ P ∪ {i} from Or.inl ys) (by sets) (by sets)
      rw [(show Disj P {i} by sets).add,n_one] at nv
      exact ⟨V,ve,vc,sub_trans (sub_left _ _) pk,by omega⟩

theorem guide_witness {l : Nat} (b : Basis M E B) (walk : Steps M E B (R ∪ {y}) x l)
    (f : Fund M B y C) (m : y ∈ E) (xc : x ∈ C) (s : R ⊆ C) (no : y ∉ R) :
    ∃ V, V ⊆ E ∧ Circ M V ∧ R ∪ {y} ⊆ V ∧ n R + (l : Int) + 2 ≤ n V := by
  obtain ⟨V,u,c,k,v⟩ := walk.follow b (fun _ _ => Iff.rfl) f m xc
    (show y ∈ R ∪ {y} from Or.inr rfl) (sub_refl _) (un_sub s (one_sub f.mem))
  rw [(show Disj R {y} by sets).add,n_one] at v
  exact ⟨V,u,c,k,by omega⟩

end Depth.Oracle
