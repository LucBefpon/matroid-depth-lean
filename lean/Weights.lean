/-
Weighted form of the two-flat selection lemma. Instead of introducing a
sum library, bound directly the size of a union of disjoint label sets
whose individual sizes are controlled by the singleton excesses.
-/
import Marked
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


variable {C : α → S α} {f : S α → Int} {score : α → Int} {H : Nat}

omit [Ground α] in
theorem join_merge (C : α → S α) (I J : S α) :
    joined C (I ∪ J) = joined C I ∪ joined C J := by
  apply s_ext.mpr; intro x
  simp only [mem_join,mem_un]
  grind only

omit [Ground α] in
theorem join_nil (C : α → S α) : joined C ∅ = ∅ := by
  apply s_ext.mpr; intro x
  simp [mem_join]

omit [Ground α] in
theorem join_single (C : α → S α) (i : α) : joined C {i} = C i := by
  rw [← empty_un ({i} : S α),join_insert,join_nil,empty_un]

/-- Each object with singleton weight at most k uses at most d four-to-k labels. -/
def Light (C : α → S α) (I : S α) (f : S α → Int) (d : Int) : Prop :=
  ∀ i, i ∈ I → ∀ k : Nat, f {i} ≤ (k : Int) → n (C i) ≤ d * (4 : Int)^k

theorem light_total (m : Weight f I) (u : Essential f I R) (s : R ⊆ I)
    (D : 0 ≤ d) (li : Light C I f d)
    (k : Nat) (a : X ⊆ R) (bound : f X ≤ (k : Int)) :
    n (joined C X) ≤ 2 * (d * (4 : Int)^k) := by
  induction k generalizing X with
  | _ =>
    by_cases ne : X = ∅
    · rw [ne,join_nil,n_zero]
      exact Int.mul_nonneg (by decide) (Int.mul_nonneg D (Int.pow_nonneg (by decide)))
    obtain ⟨i,hi,P,Q,p,q,sub,no⟩ := u X a ne
    have less : ∀ W, Flat f I W → i ∉ W → f (X ∩ W) < f X := by
      intro W w h
      have e := m.inc (X ∩ W) W (by sets) w.1 i (s (a hi)) h (w.2 i (s (a hi)) h)
      have g := m.mono _ _ (show (X ∩ W) ∪ {i} ⊆ X by sets) (sub_trans a s)
      omega
    have l := less P p (by sets)
    have r := less Q q (by sets)
    have x0 := m.nn (X ∩ P) (by sets)
    first
    | omega
    | rename_i k ih
      have y := ih (X := X ∩ P) (by sets) (by omega)
      have z := ih (X := X ∩ Q) (by sets) (by omega)
      have single := li i (s (a hi)) (k+1) (Int.le_trans
        (m.mono _ _ (one_sub hi) (sub_trans a s)) bound)
      have inc := join_sub C (show X ⊆ ((X ∩ P) ∪ (X ∩ Q)) ∪ {i} by sets)
      rw [join_insert,join_merge] at inc
      have v := n_mono inc
      have w := n_un (joined C (X ∩ P) ∪ joined C (X ∩ Q)) (C i)
      have w' := n_un (joined C (X ∩ P)) (joined C (X ∩ Q))
      rw [Int.pow_succ,← Int.mul_assoc d] at single ⊢
      omega

theorem weighted_layers (m : Weight f I) (s : X ⊆ I) (k r : Nat)
    (D : 0 ≤ d) (li : Light C I f d)
    (bound : f I ≤ (k : Int)) (pos : ∀ i, i ∈ X → 0 ≤ score i) :
    ∃ L, L ⊆ X ∧ n (joined C L) ≤ (r : Int) * (2 * (d * (4 : Int)^k)) ∧
      ∀ i, i ∈ X \ L → ∀ P Q, Flat f I P → Flat f I Q → i ∉ P ∪ Q →
        (r : Int) ≤ n (tall score i L \ (P ∪ Q)) := by
  induction r generalizing X with
  | zero =>
    exact ⟨∅,empty_sub _,by simp [join_nil],fun _ _ _ _ _ _ _ => n_nonneg _⟩
  | succ r ih =>
    obtain ⟨U,a,_,g,b⟩ := greedy I f pos
    have u := sub_trans a s
    have size := light_total m g u D li k (sub_refl U) (Int.le_trans
      (m.mono _ _ u (sub_refl _)) bound)
    obtain ⟨V,c,z,y⟩ := ih (sub_trans (sub_sd X U) s) (fun j w => pos j w.1)
    refine ⟨U ∪ V,by sets,?_,?_⟩
    · rw [join_merge]
      have := n_un (joined C U) (joined C V)
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      omega
    · intro i h P Q p q no
      have d := y i (by sets) P Q p q no
      obtain ⟨j,jp,jl,jo⟩ := b i h.1 P Q p q no
      have inc : tall score i V \ (P ∪ Q) ⊆ tall score i (U ∪ V) \ (P ∪ Q) :=
        fun _ e => ⟨⟨Or.inr e.1.1,e.1.2⟩,e.2⟩
      have ne : tall score i V \ (P ∪ Q) ≠ tall score i (U ∪ V) \ (P ∪ Q) := by
        intro e
        have w : j ∈ tall score i (U ∪ V) \ (P ∪ Q) := ⟨⟨Or.inl jp,jl⟩,jo⟩
        rw [← e] at w
        exact (c w.1.1).2 jp
      have := n_lt inc ne
      omega

def quota (H : Nat) : Int := ((H+1 : Nat) : Int) * 2 + 1

theorem quota_min (H : Nat) : 3 ≤ quota H := by unfold quota; omega
theorem quota_nn (H : Nat) : 0 ≤ quota H := by have := quota_min H; omega

theorem Parts.weighted_select (fam : Parts M E B I C) (tr : HasTree M E H)
    (k : Nat) (D : 0 ≤ d) (li : Light C I (excess M B C) d)
    (bound : excess M B C I ≤ (k : Int)) :
    ∃ L, L ⊆ I ∧ n (joined C L) ≤ quota H * (d * (4 : Int)^k) ∧
      ∀ i, i ∈ I \ L → Ready M B I C L (H+1) i := by
  by_cases e : I = ∅
  · exact ⟨∅,empty_sub _,by rw [join_nil,n_zero]
                            exact Int.mul_nonneg (quota_nn H) (Int.mul_nonneg D (Int.pow_nonneg (by decide))),
      fun _ m => False.elim (nonempty_of m.1 e)⟩
  obtain ⟨x,hx⟩ := nonempty.mp e
  have aux : ∀ i, ∃ h, i ∈ I → Exact (M ／ B) (C i) h ∧ 0 ≤ h ∧ h ≤ (H : Int) := by
    intro i
    by_cases m : i ∈ I
    · obtain ⟨h,b⟩ := ((tr.contract fam.base).restrict (fam.comp i m).1.1).minimum
      exact ⟨h,fun _ => b⟩
    · exact ⟨0,fun z => False.elim (m z)⟩
  let score := fun i => Classical.choose (aux i)
  have prop : ∀ i, i ∈ I → Exact (M ／ B) (C i) (score i) ∧ 0 ≤ score i ∧ score i ≤ (H : Int) :=
    fun i => Classical.choose_spec (aux i)
  obtain ⟨p,pm,hi⟩ := maximize I score (H : Int) (fun i m => (prop i m).2.2) x hx
  change p ∈ I at pm
  obtain ⟨U,u,b,r⟩ := weighted_layers fam.weight (sub_refl I) k (H+1) D li bound
    (score := score) (fun i m => (prop i m).2.1)
  let L := U ∪ {p}
  have incL : L ⊆ I := un_sub u (one_sub pm)
  refine ⟨L,incL,?_,?_⟩
  · have bound₁ := li p pm k (Int.le_trans
      (fam.weight.mono _ _ (one_sub pm) (sub_refl _)) bound)
    unfold L quota
    rw [join_insert,Int.add_mul,Int.one_mul,Int.mul_assoc]
    have := n_un (joined C U) (C p)
    omega
  intro i m
  let J := tall score i L
  have sub : J ⊆ L := fun _ q => q.1
  have x : J ∪ {i} ⊆ I := un_sub (sub_trans sub incL) (one_sub m.1)
  have z : p ∈ J := ⟨Or.inr rfl,hi i m.1⟩
  refine ⟨J ∪ {i},J,score i,x,sub_left _ _,sub,nonempty_of z,
    ⟨Or.inr rfl,fun q => m.2 (sub q)⟩,?_,(prop i m.1).1.1,?_⟩
  · intro j q P Q a c out
    have eq : j = i := by sets
    subst j
    have q' := r i ⟨m.1,fun g => m.2 (Or.inl g)⟩ P Q a c out
    apply Int.le_trans q' (n_mono _)
    exact fun _ w => ⟨⟨Or.inl w.1.1,w.1.2⟩,w.2⟩
  · intro j q k t
    exact Int.le_trans q.2 ((prop j (incL (sub q))).1.2 k t)


theorem Reduced.light_bound (small : Reduced M E A H) (fam : Parts M E B I C) (a : A ⊆ B)
    (k : Nat) (D : 0 ≤ d) (li : Light C I (excess M B C) d)
    (bound : excess M B C I ≤ (k : Int)) :
    n (joined C I) ≤ quota H * (d * (4 : Int)^k) := by
  obtain ⟨L,_,b,ready⟩ := fam.weighted_select small.tree k D li bound
  by_cases fit : I ⊆ L
  · exact Int.le_trans (n_mono (join_sub C fit)) b
  obtain ⟨i,p,q⟩ := not_sub fit
  have u : ({i} : S α) ⊆ I \ L := one_sub ⟨p,q⟩
  have sc := fam.scope (one_sub p)
  have fix : A ⊆ E \ joined C {i} := by have := small.marks; sets
  have eq := small.min (E \ joined C {i}) ⟨fix,sub_sd _ _,by
    intro N Q c t le
    have sub := sub_trans sc (sub_sd _ _)
    rw [show (E \ joined C {i}) ∪ Q = (E ∪ Q) \ joined C {i} by have := c.dis; sets]
    exact (fam.transfer a c).restore (fun i m => fam.ready_transfer a c (ready i m))
      (by omega) u,Trace.batch fam a ready u⟩
  obtain ⟨x,m⟩ := nonempty.mp (fam.comp i p).2.1
  have z : x ∈ joined C {i} := ⟨i,rfl,m⟩
  have := (sc z).1
  exfalso; sets


end Depth.Oracle
