/-
Rank differences from a fixed basis. Below a given height, the
validity of any proposed tree is decided by a small radius of basis
exchanges. This file treats correctness, not a machine cost model.
-/
import Binary
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

def Swap (M : Mat α) (D X : S α) (k : Int) :=
  ∃ P U, P ⊆ X \ D ∧ U ⊆ D \ X ∧ n P = k ∧ n U = k ∧ Indep M ((D \ U) ∪ P)

theorem swap_iff (b : Basis M E D) (s : X ⊆ E) (k : Int) (nn : 0 ≤ k) :
    Swap M D X k ↔ k ≤ M X - n (D ∩ X) := by
  constructor
  · rintro ⟨P,U,p,u,h,g,a⟩
    have q := a.sub (show (D ∩ X) ∪ P ⊆ (D \ U) ∪ P by sets)
    have y := M.mono (show (D ∩ X) ∪ P ⊆ X by sets)
    unfold Indep at q
    rw [(show Disj (D ∩ X) P by sets).add] at q
    omega
  · intro low
    obtain ⟨Y,i,c⟩ := extends_basis (show D ∩ X ⊆ X by sets)
      (b.2.1.sub (by sets))
    have big : k ≤ n (Y \ (D ∩ X)) := by rw [n_sd i,c.size]; omega
    obtain ⟨P,p,h⟩ := subset_size _ _ nn big
    have ys := c.1
    have ps : P ⊆ X \ D := by sets
    have j : Indep M ((D ∩ X) ∪ P) := c.2.1.sub (by sets)
    obtain ⟨Z,z,a⟩ := extends_basis (show (D ∩ X) ∪ P ⊆ D ∪ P by sets) j
    have zsub := a.1
    have eq : (D \ (D \ Z)) ∪ P = Z := by sets
    have u : D \ Z ⊆ D \ X := by sets
    have rank : n Z = n D := by
      have v := M.mono (sub_left D P)
      have y := M.mono (show D ∪ P ⊆ E by have := b.1; sets)
      rw [a.size,b.size]
      have := b.2.2
      omega
    have sizeZ : n (D \ Z) = k := by
      have q := congrArg n eq
      rw [(show Disj (D \ (D \ Z)) P by sets).add,n_sd (sub_sd _ _)] at q
      omega
    exact ⟨P,D \ Z,ps,u,h,sizeZ,by rw [eq]; exact a.2.1⟩

theorem Valid.gap (v : Valid M E R F) (sh : Short E R F t)
    (b : Basis M E D) (a : i ∈ R) :
    n (D ∩ F i) < n (below R F (F i)) + t := by
  have ds := b.1
  have e : D ∩ F i ⊆ E := by sets
  have hit := v.cover e
  have ind := b.2.1.sub (show D ∩ F i ⊆ D by sets)
  unfold Indep at ind
  have inc : paths R F (D ∩ F i) ⊆ below R F (F i) ∪ above R F (F i) := by
    intro j m
    obtain ⟨x,h,y⟩ := m.2
    rcases v.lam m.1 a ⟨x,y,h.2⟩ with p|p
    · exact Or.inl ⟨m.1,p⟩
    · exact Or.inr ⟨m.1,p⟩
  have sub := n_mono inc
  have card := n_add (below R F (F i)) (above R F (F i))
  have both : i ∈ below R F (F i) ∩ above R F (F i) :=
    ⟨⟨a,sub_refl _⟩,a,sub_refl _⟩
  have := n_pos (nonempty_of both)
  obtain ⟨x,xm,y⟩ := v.share.edge_hits a
  have u := n_mono (show above R F (F i) ⊆ above R F {x} from
    fun _ m => ⟨m.1,sub_trans (one_sub y) m.2⟩)
  have := sh.2 xm
  omega


/-- An exact test for a proposed laminar family. The cardinality
check forces the only relevant exchange radius to be at most t. -/
theorem table_iff (b : Basis M E D) (l : Lam R F) (eq : n R = n D) (sh : Short E R F t) :
    Valid M E R F ↔ ∀ i, i ∈ R →
      let k := n (D ∩ F i) - n (below R F (F i)) + 1
      1 ≤ k ∧ k ≤ t ∧ ¬Swap M D (E \ F i) k := by
  have tot := b.size
  have ds := b.1
  have split : ∀ i, n D = n (D ∩ F i) + n (D ∩ (E \ F i)) := by
    intro i
    have u : Disj (D ∩ F i) (D ∩ (E \ F i)) := by sets
    have a := u.add
    rwa [show (D ∩ F i) ∪ (D ∩ (E \ F i)) = D by sets] at a
  constructor
  · intro v i a
    have gap := v.gap sh b a
    have test := v.share (F i)
    unfold loss at test
    have z := split i
    have sub := M.mono (show D ∩ (E \ F i) ⊆ E \ F i by sets)
    have ind := b.2.1.sub (show D ∩ (E \ F i) ⊆ D by sets)
    unfold Indep at ind
    dsimp
    refine ⟨by omega,by omega,?_⟩
    rw [swap_iff b (sub_sd _ _) _ (by omega)]
    omega
  · intro check
    refine ⟨l,eq.trans tot,share_of_tests l ?_⟩
    intro i a
    obtain ⟨pos,_,no⟩ := check i a
    rw [swap_iff b (sub_sd _ _) _ (by omega)] at no
    have := split i
    unfold loss
    omega

end Depth.Oracle
