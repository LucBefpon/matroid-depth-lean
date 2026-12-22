/-
A family of groups whose dual rank is truncated at c. All computations
are with abstract finite label sets. The actual rank formula is added
as a hypothesis on the original matroid in the use of these lemmas.
-/
import Budget
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}
variable {f : S α → Int} {a b c p q : Int} {g m l : Nat}
variable {L : List (S α)} {F G : S α} {b : Nat}

inductive Groups (b : Nat) (F : S α) : S α → List (S α) → Prop
  | nil : Groups b F F []
  | cons {L : List (S α)} {G E : S α} (rest : Groups b F E L) (dj : Disj G E)
      (size : n G = room (b + L.length) + 1) : Groups b F (G ∪ E) (G :: L)

def mass (F X : S α) := n X - n (X ∩ F)
def fee : List (S α) → S α → Int
  | [], _ => 0
  | G::L, X => min 2 (n (X ∩ G)) + fee L X

def bank : List (S α) → S α → Int
  | [], _ => 0
  | G::L, X => min 2 (n (X ∩ G)) + (if n (X ∩ G) = n G then 1 else 0) + bank L X

def sigma (F : S α) (L : List (S α)) (X : S α) := n (X ∩ F) + fee L X
def capped (g : Nat) (F : S α) (L : List (S α)) (X : S α) := min (6 * (g : Int)) (sigma F L X)

theorem fee_add (L : List (S α)) (A B : S α) : fee L (A ∪ B) ≤ fee L A + fee L B := by
  induction L with
  | nil => simp [fee]
  | cons G L ih =>
    rw [fee,fee,fee]
    rw [show (A ∪ B) ∩ G = (A ∩ G) ∪ (B ∩ G) by sets]
    have := n_un (A ∩ G) (B ∩ G)
    have := n_nonneg (A ∩ G)
    have := n_nonneg (B ∩ G)
    omega

theorem sigma_add (F : S α) (L : List (S α)) (A B : S α) :
    sigma F L (A ∪ B) ≤ sigma F L A + sigma F L B := by
  unfold sigma
  rw [show (A ∪ B) ∩ F = (A ∩ F) ∪ (B ∩ F) by sets]
  have := n_un (A ∩ F) (B ∩ F)
  have := fee_add L A B
  omega

theorem bank_ge (L : List (S α)) (X : S α) : fee L X ≤ bank L X := by
  induction L with
  | nil => exact Int.le_refl _
  | cons G L ih => rw [fee,bank]; split <;> omega

theorem fee_nn (L : List (S α)) (X : S α) : 0 ≤ fee L X := by
  induction L with
  | nil => exact Int.le_refl _
  | cons G L ih => rw [fee]; have := n_nonneg (X ∩ G); omega

theorem inter_partition (dj : Disj A B) (e : A ∪ B = E) (F : S α) :
    n (E ∩ F) = n (A ∩ F) + n (B ∩ F) := by
  rw [show E ∩ F = (A ∩ F) ∪ (B ∩ F) by sets, (show Disj (A ∩ F) (B ∩ F) by sets).add]

theorem mass_add (F : S α) (dj : Disj A B) (e : A ∪ B = E) :
    mass F E = mass F A + mass F B := by
  have p := dj.add
  rw [e] at p
  unfold mass
  rw [inter_partition dj e]; omega

theorem mass_mono (F : S α) (s : A ⊆ B) : mass F A ≤ mass F B := by
  have h : A \ F ⊆ B \ F := by sets
  have z := n_mono h
  rw [show A \ F = A \ (A ∩ F) by sets,show B \ F = B \ (B ∩ F) by sets,
    n_sd (by sets),n_sd (by sets)] at z
  exact z

theorem Groups.fixed (a : Groups b F E L) : F ⊆ E := by
  induction a with
  | nil => exact sub_refl _
  | cons _ _ _ ih => exact sub_trans ih (sub_right _ _)

theorem mass_split (d : Groups b F E L) (dj : Disj G E) (s : X ⊆ G ∪ E) :
    mass F X = n (X ∩ G) + mass F (X ∩ E) := by
  have q := d.fixed
  rw [mass_add F (show Disj (X ∩ G) (X ∩ E) by sets)
    (show (X ∩ G) ∪ (X ∩ E) = X by sets)]
  unfold mass
  rw [show X ∩ G ∩ F = ∅ by sets,n_zero]; omega

theorem Groups.avoid (d : Groups b F E L) (dj : Disj X E) : fee L X = 0 ∧ bank L X = 0 := by
  induction d with
  | nil => exact ⟨rfl,rfl⟩
  | @cons L G W r dis z ih =>
    have p := room_two (b+L.length)
    obtain ⟨a,c⟩ := ih (by sets)
    rw [fee,bank,show X ∩ G = ∅ by sets,n_zero,a,c]
    split <;> omega

theorem tail_eq (d : Groups b F E L) (X : S α) :
    fee L X = fee L (X ∩ E) ∧ bank L X = bank L (X ∩ E) := by
  induction d generalizing X with
  | nil => exact ⟨rfl,rfl⟩
  | @cons L G W r dis z ih =>
    rw [fee,bank,fee,bank]
    have a := ih X
    have c := ih (X ∩ (G ∪ W))
    rw [show X ∩ (G ∪ W) ∩ W = X ∩ W by sets] at c
    rw [show X ∩ (G ∪ W) ∩ G = X ∩ G by sets,a.1,a.2,c.1,c.2]
    exact ⟨rfl,rfl⟩


theorem Groups.totals (d : Groups b F E L) :
    mass F E = room (b+L.length) - room b + (L.length : Int) ∧
    fee L E = 2 * (L.length : Int) ∧ bank L E = 3 * (L.length : Int) := by
  induction d with
  | nil =>
    simp [mass,fee,bank,show F ∩ F = F by sets]
  | @cons L G W r dj z ih =>
    have p := room_two (b+L.length)
    have q := tail_eq r (G ∪ W)
    rw [show (G ∪ W) ∩ W = W by sets] at q
    rw [mass_add _ dj rfl,fee,bank,q.1,q.2,List.length_cons,
        show (G ∪ W) ∩ G = G by sets,
        show mass F G = n G by unfold mass; have := r.fixed; rw [show G ∩ F = ∅ by sets,n_zero]; omega]
    simp only [ite_true, Nat.add_succ,room_succ,Int.natCast_succ]
    omega

theorem Groups.charge (d : Groups b F E L) (s : X ⊆ E) : fee L X ≤ mass F X := by
  induction d generalizing X with
  | nil =>
    unfold mass
    rw [show X ∩ F = X by sets,fee]; omega
  | @cons L G W r dj z ih =>
    rw [fee,(tail_eq r X).1,mass_split r dj s]
    have := ih (show X ∩ W ⊆ W by sets)
    omega

theorem Groups.bank_small (d : Groups b F E L) (s : X ⊆ E) (e : mass F X ≤ room b) :
    bank L X = fee L X := by
  induction d generalizing X with
  | nil => rfl
  | @cons L G W r dj z ih =>
    have p := room_le (show b ≤ b + L.length by omega)
    have q := tail_eq r X
    have m := mass_mono F (show X ∩ W ⊆ X by sets)
    have u := ih (show X ∩ W ⊆ W by sets) (by omega)
    have v := mass_split r dj s
    have n0 := r.charge (show X ∩ W ⊆ W by sets)
    have y := fee_nn L (X ∩ W)
    have o : n (X ∩ G) ≠ n G := by omega
    rw [bank,fee,q.1,q.2,u,ite_eq_right o]; omega

theorem Groups.bank_split (d : Groups b F E L) (dj : Disj A B) (s : A ∪ B ⊆ E)
    (clean : bank L A = fee L A) : bank L (A ∪ B) ≤ fee L A + bank L B := by
  induction d generalizing A B with
  | nil => simp [fee,bank]
  | @cons L G W r dis z ih =>
    have p := room_two (b+L.length)
    have lower := bank_ge L A
    rw [bank,fee] at clean
    have little : n (A ∩ G) ≠ n G := by intro e; rw [ite_eq_left e] at clean; omega
    rw [ite_eq_right little] at clean
    have u := tail_eq r A
    have v := tail_eq r B
    have w := tail_eq r (A ∪ B)
    have x := ih (A := A ∩ W) (B := B ∩ W) (by sets) (by sets) (by omega)
    rw [show (A ∩ W) ∪ (B ∩ W) = (A ∪ B) ∩ W by sets] at x
    rw [bank,fee,bank,u.1,v.2,w.2]
    have a := n_nonneg (A ∩ G)
    have y := n_nonneg (B ∩ G)
    have t := n_mono (show B ∩ G ⊆ G by sets)
    have h := inter_partition dj rfl G
    split <;> split <;> omega


theorem Groups.pair (d : Groups b F E L) (m : G ∈ L) (s : X ⊆ G) :
    sigma F L X = pairRank X := by
  induction d with
  | nil => simp at m
  | @cons L A W r dj z ih =>
    simp only [List.mem_cons] at m
    rcases m with h|h
    · subst G
      have := r.fixed
      unfold sigma pairRank
      rw [fee,show X ∩ F = ∅ by sets,n_zero,show X ∩ A = X by sets,
        (r.avoid (X := X) (by sets)).1]
      omega
    · have sub : G ⊆ W := by
        clear ih dj z
        induction r with
        | nil => simp at h
        | @cons L' U V r' dj' z' ih' =>
          simp only [List.mem_cons] at h
          rcases h with e|e
          · subst G; exact sub_left _ _
          · exact sub_trans (ih' e) (sub_right _ _)
      have v := ih h
      unfold sigma at v ⊢
      rw [fee,show X ∩ A = ∅ by sets,n_zero]
      omega

def Pieces (L : List (S α)) (X : S α) (m : Nat) :=
  ∀ G, G ∈ L → n (X ∩ G) ≤ room m

theorem Groups.pieces (d : Groups b F E L) (pos : 0 < g)
    (r : DualRank M X (capped g F L)) (tr : HasTree M X (2 * (m : Int))) :
    Pieces L X m := by
  intro U u
  have p : n (X ∩ U) ≤ pairSize (2*m) := by
    apply small_pair r (by sets) _ (tr.mono (by omega))
    intro Y y
    unfold capped
    rw [d.pair u (show Y ⊆ U by sets)]
    unfold pairRank
    omega
  rw [pair_even] at p
  exact p

theorem piece_tail (z : Pieces (G :: L) X m) (W : S α) : Pieces L (X ∩ W) m :=
  fun V h => Int.le_trans (n_mono (show X ∩ W ∩ V ⊆ X ∩ V by sets))
    (z V (List.mem_cons_of_mem _ h))

theorem Groups.total_small (d : Groups b F E L) (s : X ⊆ E) (p : Pieces L X m) :
    mass F X ≤ (L.length : Int) * room m := by
  induction d generalizing X with
  | nil =>
    simp [mass,show X ∩ F = X by sets]
  | @cons L G W r dj z ih =>
    have u := ih (show X ∩ W ⊆ W by sets) (piece_tail p _)
    have y := p G (by simp)
    rw [mass_split r dj s,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega


/-- A whole group occurring in a side part consumes a position that
could take at least room b - 1 further elements, by its exact size. -/
theorem Groups.positions (d : Groups b F E L) (s : X ⊆ E) (p : Pieces L X m) :
    ∃ k : Nat, 2 * (k : Int) ≤ fee L X ∧
      mass F X ≤ (k : Int) * room m + fee L X ∧
      (fee L X < bank L X → mass F X + room b - 1 ≤ (k : Int) * room m + fee L X) := by
  induction d generalizing X with
  | nil =>
    refine ⟨0,?_⟩
    simp [mass,fee,bank,show X ∩ F = X by sets]
  | @cons L G W r dj z ih =>
    obtain ⟨k,num,fit,extra⟩ := ih (show X ∩ W ⊆ W by sets) (piece_tail p _)
    have y := p G (by simp)
    have lim := room_two (b+L.length)
    have q := tail_eq r X
    have nn := n_nonneg (X ∩ G)
    rw [mass_split r dj s,fee,bank,q.1,q.2]
    by_cases sm : n (X ∩ G) ≤ 1
    · refine ⟨k,?_⟩
      rw [ite_eq_right (show n (X ∩ G) ≠ n G by omega)]
      omega
    · refine ⟨k+1,?_⟩
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
      split
      · rename_i eq
        have := room_le (show b ≤ b+L.length by omega)
        have := more_room (show room (b+L.length) < room m by omega)
        omega
      · omega

theorem Groups.use_room {w : Int} (d : Groups (3*g) F E L) (s : X ⊆ E)
    (p : Pieces L X (4*g - (w + fee L X).toNat / 2))
    (nn : 0 ≤ w) (mx : w + fee L X ≤ 3 * (g : Int) - 1) :
    mass F X ≤ slots g w - slots g (w + fee L X) + fee L X ∧
    (fee L X < bank L X →
    mass F X + room (3*g) - 1 ≤ slots g w - slots g (w + fee L X) + fee L X) := by
  obtain ⟨k,lim,u,v⟩ := d.positions s p
  have a := pay_slots g w _ k nn lim mx
  unfold slots at *
  omega

end Depth.Oracle
