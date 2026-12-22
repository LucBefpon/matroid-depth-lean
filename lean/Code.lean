/-
The length estimate for the hierarchy code. Geometric summation by
successive binary choices avoids introducing a separate string model.
-/
import Slice
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {a b c r s p q : Int} {f : S α → Int} {Dg ℓ : α → Int}


def words (b : Int) := (2 : Int)^b.toNat

theorem words_mono (g : a ≤ b) : words a ≤ words b := pow_two_mono (by omega)

theorem words_pos (a : Int) : 1 ≤ words a := by
  unfold words
  have := pow_two_bigger a.toNat
  omega

theorem words_add (g : 0 ≤ a) (u : 0 ≤ b) : words (a+b) = words a * words b := by
  unfold words
  rw [show (a+b).toNat = a.toNat+b.toNat by omega,Int.pow_add]

theorem words_succ (g : 0 ≤ a) : words (a+1) = words a * 2 := by
  rw [words_add g (by decide)]
  rfl

theorem group_code {I : S α} {a : Int} (v : α → Int) (F : α → S α)
    (start : a ≤ b) (lo : ∀ i, i ∈ I → a ≤ v i)
    (bound : ∀ r, a ≤ r → groupAt I v r ≠ ∅ →
       r+1 ≤ b ∧ n (joined F (groupAt I v r)) ≤ words (b-r-1)) :
    n (joined F I) ≤ words (b-a) := by
  by_cases z : a < b
  · let J : S α := fun i => i ∈ I ∧ a < v i
    have eq : groupAt I v a ∪ J = I := by
      refine sub_anti (un_sub (fun _ m => m.1) (fun _ m => m.1)) ?_
      intro i p
      by_cases q : v i = a
      · exact Or.inl ⟨p,q⟩
      exact Or.inr ⟨p,by have := lo _ p; omega⟩
    have u : n (joined F (groupAt I v a)) ≤ words (b-a-1) := by
      by_cases e : groupAt I v a = ∅
      · rw [e,join_nil,n_zero]
        have := words_pos (b-a-1)
        omega
      exact (bound a (Int.le_refl _) e).2
    have t : n (joined F J) ≤ words (b-(a+1)) := by
      apply group_code (a:=a+1) v F (by omega) (fun _ p => p.2)
      intro r w
      have e : groupAt J v r = groupAt I v r := by
        refine sub_anti (fun i h => ⟨h.1.1,h.2⟩) ?_
        exact fun i h => ⟨⟨h.1,by rw [h.2]; omega⟩,h.2⟩
      rw [e]
      exact bound _ (by omega)
    have q := n_un (joined F (groupAt I v a)) (joined F J)
    rw [← join_merge,eq] at q
    rw [show b-(a+1)=b-a-1 by omega] at t
    rw [show b-a=b-a-1+1 by omega,words_succ (by omega)]
    omega
  have e : I = ∅ := by
    refine sub_anti (fun i p => ?_) (empty_sub _)
    have g := lo i p
    have := (bound _ g (nonempty_of (show i ∈ groupAt I v (v i) from ⟨p,rfl⟩))).1
    omega
  rw [e,join_nil,n_zero]
  have := words_pos (b-a)
  omega
termination_by (b-a).toNat
decreasing_by omega


def quotientTier (c t : Int) := (t+c)/(c+1)

def binTier (c t : Int) := quotientTier c t / 4

def award (c h d t : Int) := max 0 (quotientTier c t - c - (h-d) - 2)

theorem quotient_bounds (u : 0 ≤ c) (v : 0 ≤ t) :
    0 ≤ quotientTier c t ∧ (c+1)*(quotientTier c t-1) < t ∧
      t ≤ (c+1)*quotientTier c t := by
  unfold quotientTier
  have := Int.mul_ediv_add_emod (t+c) (c+1)
  have := Int.emod_nonneg (t+c) (show c+1 ≠ 0 by omega)
  have := Int.emod_lt_of_pos (t+c) (show 0 < c+1 by omega)
  rw [Int.mul_sub,Int.mul_one]
  exact ⟨Int.ediv_nonneg (by omega) (by omega),by omega,by omega⟩

theorem bin_nn (u : 0 ≤ c) (v : 0 ≤ t) : 0 ≤ binTier c t := by
  unfold binTier
  have := (quotient_bounds u v).1
  omega

theorem award_pos (u : 0 ≤ c) (v : 0 ≤ t) (w : d ≤ h) (g : 0 < award c h d t) :
    0 < t ∧ (c+1)*(award c h d t+c+(h-d)+1) < t := by
  obtain ⟨_,m,_⟩ := quotient_bounds u v
  have e : award c h d t+c+(h-d)+1 = quotientTier c t-1 := by
    unfold award at *
    omega
  rw [e]
  have := Int.mul_nonneg (show 0 ≤ c+1 by omega) (show 0 ≤ quotientTier c t-1 by omega)
  omega

theorem Layering.bin (u : Layering f I X Dg ℓ c) (v : 0 ≤ c) (p : Int) :
    n (groupAt X (fun i => binTier c (ℓ i)) p) ≤ words (2*c+3) := by
  let Y := groupAt X (fun i => binTier c (ℓ i)) p
  have z : (c+1)*(4*p+3) = (c+1)*(4*p) + 3*(c+1) := by
    rw [Int.mul_add,Int.mul_comm (c+1) 3]
  have b : n Y ≤ ((c+1)*(4*p+3) - ((c+1)*(4*p)-c) + 1)*((2 : Int)^(c.toNat+1)-1) := by
    apply group_bound ℓ (by omega)
    · intro i h
      have e : quotientTier c (ℓ i)/4 = p := h.2
      obtain ⟨_,l,r⟩ := quotient_bounds v (u.nn i h.1)
      rw [Int.mul_sub,Int.mul_one] at l
      have m := Int.mul_le_mul_of_nonneg_left
        (show 4*p ≤ quotientTier c (ℓ i) by omega) (show 0 ≤ c+1 by omega)
      have m := Int.mul_le_mul_of_nonneg_left
        (show quotientTier c (ℓ i) ≤ 4*p+3 by omega) (show 0 ≤ c+1 by omega)
      omega
    intro k _ _
    exact Int.le_trans (n_mono (show groupAt Y ℓ k ⊆ groupAt X ℓ k from
      fun _ h => ⟨h.1.1,h.2⟩)) (u.size k)
  rw [show (c+1)*(4*p+3) - ((c+1)*(4*p)-c) + 1 = 4*(c+1) by omega] at b
  have dd := pow_two_bigger c.toNat
  have tt : 4*(c+1) ≤ words (c+2) := by
    rw [words_add v (by decide)]
    change 4*(c+1) ≤ (2 : Int)^c.toNat * 4
    omega
  have t1 : (2 : Int)^(c.toNat+1) = words (c+1) := by
    unfold words
    rw [Int.toNat_add v (by decide)]
    rfl
  rw [t1] at b
  rw [show 2*c+3 = c+2+(c+1) by omega,words_add (by omega) (by omega)]
  exact Int.le_trans b (Int.mul_le_mul tt (by omega) (by have := words_pos (c+1); omega)
    (by omega))


def tierBits (c t : Int) := 3*c + binTier c t + 6

/-- A component may use one extra bit for the two sides of its split. -/
theorem Layering.code (u : Layering f I X Dg ℓ c) (v : 0 ≤ c) (ne : X ≠ ∅)
    (bnd : ∀ i, i ∈ X → tierBits c (ℓ i) ≤ t ∧
      n (F i) ≤ words (t - tierBits c (ℓ i)+1)) :
    c+1 ≤ t ∧ n (joined F X) ≤ words (t-c-1) := by
  have w (i : α) (g : i ∈ X) : 3*c + binTier c (ℓ i) + 6 ≤ t ∧
        n (F i) ≤ words (t-(3*c + binTier c (ℓ i) + 6)+1) := bnd i g
  have nn (i : α) (g : i ∈ X) := bin_nn v (u.nn i g)
  obtain ⟨j,y⟩ := nonempty.mp ne
  have c0 : c+1 ≤ t := by have := (w j y).1; have := nn j y; omega
  refine ⟨c0,?_⟩
  rw [← Int.sub_zero (t-c-1)]
  apply group_code (fun i => binTier c (ℓ i)) F (by omega) nn
  intro p lo ne
  obtain ⟨k,g,e⟩ := nonempty.mp ne
  have b := (w k g).1
  change binTier c (ℓ k) = p at e
  refine ⟨by omega,?_⟩
  let Y := groupAt X (fun i => binTier c (ℓ i)) p
  have s : n (joined F Y) ≤ n Y * words (t-3*c-p-5) := by
    apply join_size
    rintro i ⟨x,y⟩
    change binTier c (ℓ i) = p at y
    exact Int.le_trans (w i x).2 (words_mono (by omega))
  rw [show t-c-1-p-1 = 2*c+3+(t-3*c-p-5) by omega,words_add (by omega) (by omega)]
  exact Int.le_trans s (Int.mul_le_mul_of_nonneg_right (u.bin v p)
    (by have := words_pos (t-3*c-p-5); omega))

def wordBudget (r h s : Int) := (13*r + 26*(h+1) + s)/4

theorem wordBudget_mono {r' h' s' : Int}
    (u : r ≤ r') (v : h ≤ h') (w : s ≤ s') :
    wordBudget r h s ≤ wordBudget r' h' s' := by unfold wordBudget; omega

theorem wordBudget_step {r' h' : Int} (u : r'+c+(h-d) ≤ r) (v : h'+1 ≤ h)
    (e : d ≤ h) :
    tierBits c t + wordBudget r' h' (s-award c h d t) ≤ wordBudget r h s := by
  unfold wordBudget tierBits binTier award
  omega

theorem wordBudget_final (u : c ≤ r) (v : 0 ≤ h) (w : 0 ≤ d)
    (l : award c h d t ≤ s) :
    tierBits c t ≤ wordBudget r h s := by
  unfold wordBudget tierBits binTier award at *
  omega

end Depth.Oracle
