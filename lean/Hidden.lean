/-
Upper witnesses for the ordinary and rank-lowered dual formulas.
We distinguish the depth proof from rational realizability and query
indistinguishability, both treated in the written argument.
-/
import Full
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}
variable {f : S α → Int} {a b c p q : Int} {g m l : Nat}
variable {L : List (S α)} {F G : S α} {b : Nat}
variable {w t : Int}

theorem Groups.insert_fixed (d : Groups b F E L) (v : Disj Z E) :
    Groups b (Z ∪ F) (Z ∪ E) L := by
  induction d with
  | nil => exact Groups.nil
  | @cons L G W r dj z ih =>
    rw [show Z ∪ (G ∪ W) = G ∪ (Z ∪ W) by sets]
    exact Groups.cons (ih (by sets)) (by sets) z

/-- The chosen label from the first group becomes an ordinary singleton. -/
theorem capped_after (d : Groups b F E L) (dj : Disj G E) (sub : Q ⊆ G)
    (one : n Q = 1) (s : X ⊆ Q ∪ E) (g : Nat) :
    capped g F (G :: L) X = capped g (Q ∪ F) L X := by
  have pf := d.fixed
  have q := inter_partition (show Disj (X ∩ Q) (X ∩ F) by sets)
      (show (X ∩ Q) ∪ (X ∩ F) = X ∩ (Q ∪ F) by sets) X
  rw [show X ∩ (Q ∪ F) ∩ X = X ∩ (Q ∪ F) by sets,show X ∩ Q ∩ X = X ∩ Q by sets,
      show X ∩ F ∩ X = X ∩ F by sets] at q
  have v := n_mono (show X ∩ Q ⊆ Q by sets)
  unfold capped sigma
  rw [fee,show X ∩ G = X ∩ Q by sets]
  omega

theorem Groups.capped_full (d : Groups (3*g) F E L)
    (sz : n F + (L.length : Int) = 12*(g : Int)+1) :
    capped g F L E = 6 * (g : Int) := by
  have v := d.totals.2.1
  unfold capped sigma
  rw [show E ∩ F = F by have := d.fixed; sets,v]
  omega

theorem groups_end (pos : 0 < g) (z : Z ⊆ E) (sz : n Z = 6 * (g : Int))
    (tot : n E = 12*(g : Int)+1)
    (formula : ∀ X, X ⊆ E → X ≠ Z → f X = capped g E [] X)
    (special : 6 * (g : Int)-1 ≤ f Z) (du : DualRank M E f) :
    HasTree M E (f Z + 1) := by
  let B := E \ Z
  have b : B ⊆ E := sub_sd E Z
  have nB : n B = 6 * (g : Int)+1 := by unfold B; rw [n_sd z]; omega
  have dj : Disj Z B := (sd_disj _ _).sym
  have e : Z ∪ B = E := split_un' z
  have r : f E = 6 * (g : Int) := by
    rw [formula _ (sub_refl _) (by intro h; rw [h] at tot; omega)]
    unfold capped sigma
    rw [fee,show E ∩ E = E by sets]; omega
  have t : f B = 6 * (g : Int) := by
    rw [formula _ b (by intro h; rw [h] at nB; omega)]
    unfold capped sigma
    rw [fee,show B ∩ E = B by sets]; omega
  have left := (du.side dj e).total
  have right := (du.side dj.sym (by rw [un_comm,e])).total
  have l := (HasTree.rank (M ／ B) Z).mono (show _ ≤ 1 by omega)
  have h := (HasTree.rank (M ／ Z) B).mono (show _ ≤ 1 by omega)
  have q := prefix_join dj l h
  have y := du.cost dj e
  rw [e] at q
  exact q.mono (by omega)


theorem groups_peel (pos : 0 < g) {F E : S α} {L : List (S α)}
    (d : Groups (3*g) F E L)
    (sz : n F + (L.length : Int) = 12*(g : Int)+1)
    (mark : ∀ G, G ∈ L → n (Z ∩ G) = 1)
    (z : Z ⊆ E) (size : n Z = 6 * (g : Int))
    (formula : ∀ X, X ⊆ E → X ≠ Z → f X = capped g F L X)
    (special : 6 * (g : Int)-1 ≤ f Z) {M : Mat α} (du : DualRank M E f) :
    HasTree M E (2 * (L.length : Int) + f Z + 1) := by
  cases d with
  | nil =>
    simp only [List.length_nil,Int.natCast_zero,Int.mul_zero,Int.zero_add,Int.add_zero] at *
    exact groups_end pos z size sz formula special du
  | @cons L G W r dj eq =>
    let Q := Z ∩ G
    let A := G \ Q
    let B := Q ∪ W
    have b : B ⊆ G ∪ W := by unfold B Q; sets
    have q : Q ⊆ G := by unfold Q; sets
    have one : n Q = 1 := mark G (by simp)
    have a : Q ⊆ Z := by unfold Q; sets
    have zp : Z ⊆ B := by unfold B Q; sets
    have dis : Disj A B := by unfold A B; sets
    have e : A ∪ B = G ∪ W := by unfold A B; sets
    have s : n A = room (3*g+L.length) := by unfold A; rw [n_sd q,one]; omega
    have h := room_two (3*g+L.length)
    have v : Groups (3*g) (Q ∪ F) B L := r.insert_fixed (by sets)
    have tot : n (Q ∪ F) + (L.length : Int) = 12*(g : Int)+1 := by
      rw [(show Disj Q F by have := r.fixed; sets).add]
      rw [List.length_cons] at sz; omega
    have onB : ∀ X, X ⊆ B → X ≠ Z → f X = capped g (Q ∪ F) L X :=
      fun X x neq => (formula X (sub_trans x b) neq).trans (capped_after r dj q one x g)
    have full : f B = 6*(g : Int) := by
      have enough := n_mono v.fixed
      have x := v.totals
      have y := room_le (show 3*g ≤ 3*g+L.length by omega)
      have m := v.fixed
      have nn := x.1
      unfold mass at nn
      rw [show B ∩ (Q ∪ F) = Q ∪ F by sets] at nn
      have ne : B ≠ Z := by intro h; rw [← h] at size; omega
      exact (onB B (sub_refl _) ne).trans (v.capped_full tot)
    have top : f (G ∪ W) = 6*(g : Int) := by
      have eqb := dis.add
      rw [e] at eqb
      have le := n_mono zp
      have ne : G ∪ W ≠ Z := by intro h; rw [h] at eqb; omega
      exact (formula _ (sub_refl _) ne).trans ((Groups.cons r dj eq).capped_full sz)
    have pp : ∀ X, X ⊆ A → f X = pairRank X := by
      intro X x
      have no : X ≠ Z := by
        intro y
        rw [y] at x
        have : Z = ∅ := by sets
        rw [this,n_zero] at size
        omega
      rw [formula X (by sets) no]
      unfold capped
      rw [(Groups.cons r dj eq).pair (G := G) (by simp) (by unfold A at x; sets)]
      unfold pairRank
      omega
    have u : DualRank (M ／ B) A pairRank :=
      fun X x => ((du.side dis e) X x).trans (pp X x)
    have ls := pair_fits (m := 3*g+L.length) u s
    have rs := groups_peel pos v tot (fun _ h => mark _ (List.mem_cons_of_mem _ h))
      zp size onB special (du.side dis.sym (by rw [un_comm,e]))
    have p := du.cost dis e
    rw [pp A (sub_refl _),full,top] at p
    unfold pairRank at p
    have res := prefix_join dis (ls.mono (show _ ≤ 2*(L.length : Int)+f Z+1 by omega)) rs
    rw [e] at res
    rw [List.length_cons,Int.natCast_succ]
    exact res.mono (by omega)
termination_by L.length
decreasing_by all_goals simp_all only [List.length_cons] <;> omega


theorem groups_separate (pos : 0 < g) (d : Groups (3*g) F E L)
    (len : L.length = g) (sz : n F = 11*(g : Int)+1)
    (mark : ∀ G, G ∈ L → n (Z ∩ G) = 1)
    (z : Z ⊆ E) (size : n Z = 6 * (g : Int))
    (unmodified : DualRank M E (capped g F L))
    (lowered : DualRank N E f)
    (agree : ∀ X, X ⊆ E → X ≠ Z → f X = capped g F L X)
    (special : f Z = 6 * (g : Int)-1) :
    Exact M E (8*(g : Int)+1) ∧ HasTree N E (8*(g : Int)) ∧
    (∀ X, X ⊆ E → X ≠ E \ Z → M X = N X) ∧ M (E \ Z) = N (E \ Z)+1 := by
  have base : n F + (L.length : Int) = 12*(g : Int)+1 := by omega
  have fixed : n (E ∩ F) = 11*(g : Int)+1 := by
    rw [show E ∩ F = F by have := d.fixed; sets,sz]
  have big := n_mono d.fixed
  have diff : E ≠ Z := by intro h; rw [← h] at size; omega
  have totals : M E = N E := by
    rw [unmodified.total,lowered.total,agree _ (sub_refl _) diff]
  have mark_eq : sigma F L Z = n Z := by
    have aux : ∀ {F' E' : S α} {L' : List (S α)}, Groups (3*g) F' E' L' →
        (∀ G, G ∈ L' → n (Z ∩ G) = 1) → ∀ X, X ⊆ Z → X ⊆ E' → sigma F' L' X = n X := by
      intro F' E' L' str
      induction str with
      | nil =>
        intro _ X _ s
        unfold sigma
        rw [fee,show X ∩ F' = X by sets]; omega
      | @cons L G W r dj eq ih =>
        intro y X sub s
        have p := ih (fun _ m => y _ (List.mem_cons_of_mem _ m)) (X ∩ W) (by sets) (by sets)
        have a := n_mono (show X ∩ G ⊆ Z ∩ G by sets)
        have b := y G (by simp)
        have q := mass_split r dj s
        unfold mass at q
        unfold sigma at p ⊢
        rw [fee,(tail_eq r X).1]; omega
    exact aux d mark Z (sub_refl _) z
  have q : capped g F L Z = 6 * (g : Int) := by unfold capped; omega
  have tr := groups_peel pos d base mark z size
    (f := capped g F L) (fun _ _ _ => rfl) (by omega) unmodified
  have tr' := groups_peel pos d base mark z size agree (by omega) lowered
  have no := groups_lower d len pos sz unmodified
  refine ⟨⟨tr.mono (by omega),?_⟩,tr'.mono (by omega),?_,?_⟩
  · intro h s
    by_cases u : h ≤ 8*(g : Int)
    · exact False.elim (no (s.mono u))
    omega
  · intro X s e
    have u : E \ Z ≠ X := Ne.symm e
    have eq := agree (E \ X) (sub_sd _ _) (by intro h; apply u; sets)
    have a := unmodified _ (sub_sd E X)
    have b := lowered _ (sub_sd E X)
    unfold loss at a b
    rw [show E \ (E \ X) = X by sets] at a b
    omega
  · have a := unmodified Z z
    have b := lowered Z z
    unfold loss at a b
    omega

end Depth.Oracle
