/-
Peel marked components. The unmarked labels have at most one starting
side at the root and two per split of a marked component. This gives an
exponential bound with a linear factor for protected labels.
-/
import Band
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {a b c r s p q : Int} {f : S α → Int} {Dg ℓ : α → Int}


variable {H : Int}

def shortCodes (H : Int) := words (11*H+6)

def expBound (H : Int) := words (12*(H+1))

def startCost (H h : Int) := 2*h*shortCodes H + 1

theorem start_cost_one (H : Int) (u : 0 ≤ h) : 1 ≤ startCost H h := by
  have a : 1 ≤ shortCodes H := words_pos _
  have := Int.mul_nonneg (show 0 ≤ 2*h by omega) (show 0 ≤ shortCodes H by omega)
  unfold startCost
  omega

theorem start_pay (H : Int) (step : d < h) (pos : 0 < t) :
    2*shortCodes H + t*startCost H d ≤ t*startCost H h := by
  have a : 1 ≤ shortCodes H := words_pos _
  have b := Int.mul_le_mul_of_nonneg_right (show 2+2*d ≤ 2*h by omega)
    (show 0 ≤ shortCodes H by omega)
  rw [Int.add_mul] at b
  have v : 2*shortCodes H + startCost H d ≤ startCost H h := by unfold startCost; omega
  have := Int.mul_le_mul_of_nonneg_left v (show 0 ≤ t by omega)
  have u := Int.mul_le_mul_of_nonneg_right (show 1 ≤ t by omega)
    (show 0 ≤ 2*shortCodes H by omega)
  rw [Int.one_mul] at u
  rw [Int.mul_add] at this
  omega

theorem BoundedScore.summ (p : BoundedScore M E A X h (border M E X+h) s)
    (e : X ⊆ E) (g : Summ (M ／ (E \ X)) X Y) :
    BoundedScore M E A Y h (border M E Y+h) s :=
  p.child e g.1 (by rw [(border_summ g.1).mpr g]; omega)
    (by have := border_piece e g; omega)

/-- A bound on every unmarked subinstance that may be reached
at a remaining height compatible with the cost of the cut. -/
def OpenLimit (M : Mat α) (E A X : S α) (h H : Int) :=
  ∀ ⦃Y⦄, Y ⊆ X → Disj A Y → ∀ d, border (M ／ (E \ X)) X Y + d ≤ h →
    HasTree (M ／ (E \ Y)) Y d → n Y ≤ shortCodes H

theorem OpenLimit.below (p : OpenLimit M E A X h H)
    (e : X ⊆ E) (u : Y ⊆ X) (v : border (M ／ (E \ X)) X Y + t ≤ h) :
    OpenLimit M E A Y t H := by
  intro Z s dis d ok tr
  have w := border_nested (M ／ (E \ X)) u s
  rw [subside M e u] at w
  exact p (sub_trans s u) dis d (by omega) tr

theorem OpenLimit.summ (p : OpenLimit M E A X h H) (e : X ⊆ E)
    (g : Summ (M ／ (E \ X)) X Y) :
    OpenLimit M E A Y h H :=
  p.below e g.1 (by rw [(border_summ g.1).mpr g]; omega)

theorem OpenLimit.marked {h : Int} {X : S α}
    (p : OpenLimit M E A X h H) (e : X ⊆ E) (tr : HasTree (M ／ (E \ X)) X h) :
    n X ≤ shortCodes H + n (X ∩ A)*startCost H h := by
  have nn := tr.nonneg
  by_cases free : Disj A X
  · rw [free.sym.inter,n_zero,Int.zero_mul,Int.add_zero]
    exact p (sub_refl X) free h (by rw [border_self]; omega) tr
  obtain ⟨x,hx,ax⟩ : Hit X A := by sets
  obtain ⟨D,mem,c⟩ := exists_comp (M ／ (E \ X)) hx
  have sub := c.1.1
  have pos := n_pos (nonempty_of (show x ∈ D ∩ A from ⟨mem,ax⟩))
  have other := Ht.summ_sd c.1
  have left := (p.summ e other).marked (sub_trans other.1 e)
    ((tr.restrict other.1).eqOn (summ_side e other).symm)
  have rem : n ((X \ D) ∩ A) = n (X ∩ A) - n (D ∩ A) := by
    rw [show (X \ D) ∩ A = (X ∩ A) \ (D ∩ A) by sets,n_sd (by sets)]
  rw [rem,Int.sub_mul,n_sd sub] at left
  suffices n D ≤ n (D ∩ A)*startCost H h by omega
  by_cases b : n D ≤ 1
  · have z := Int.mul_le_mul_of_nonneg_left (start_cost_one H nn) (n_nonneg (D ∩ A))
    rw [Int.mul_one] at z
    omega
  obtain ⟨d,opt,_,low⟩ := (tr.restrict sub).minimum
  obtain ⟨Y,Z,k,dj,both,l,r⟩ := cut_pair e c opt (by omega)
  have qe := sub_trans sub e
  have step := l.step
  have pr := p.summ e c.1
  have child (W : S α) (d' : CutBelow M E D W d k) :
      n W ≤ shortCodes H + n (W ∩ A)*startCost H (d-k) :=
    (pr.below qe d'.sub (by rw [d'.cost]; omega)).marked (sub_trans d'.sub qe) d'.tree
  have a := child Y l
  have u := child Z r
  have eq := (dj.shrink (show Y ∩ A ⊆ Y by sets) (show Z ∩ A ⊆ Z by sets)).add
  rw [show (Y ∩ A) ∪ (Z ∩ A) = D ∩ A by sets] at eq
  have pay := start_pay (d:=d-k) (h:=h) H (by omega) pos
  rw [eq,Int.add_mul,Int.add_mul] at pay
  have cnt := dj.add
  rw [both] at cnt
  rw [eq,Int.add_mul]
  omega
termination_by (h.toNat,(n X).toNat)
decreasing_by
  · have := n_lt other.1 (by sets); have := n_nonneg (X \ D)
    decreasing_tactic
  · have := l.tree.nonneg
    decreasing_tactic


theorem BoundedScore.marked
    (p : BoundedScore M E A X h (border M E X+h) (5*H))
    (e : X ⊆ E) (up : border M E X+h ≤ H) (tr : HasTree (M ／ (E \ X)) X h) :
    n X ≤ shortCodes H + n (X ∩ A)*startCost H h := by
  apply OpenLimit.marked _ e tr
  intro Y s free d cap tree
  have r := border_nested M e s
  have u := sub_trans s e
  have := border_nn M u
  exact Int.le_trans ((p.child e s cap (by omega)).unmarked u free tree)
    (words_mono (by unfold limitBits wordBudget; omega))

theorem start_total (u : 0 ≤ H) (v : 0 ≤ t) :
    shortCodes H + t*startCost H H ≤ (1+t)*expBound H := by
  have p : 1 ≤ shortCodes H := words_pos _
  have e : H+1 ≤ words H := by
    have := pow_two_bigger H.toNat
    unfold words
    omega
  have total : expBound H = 64*words H*shortCodes H := by
    unfold expBound shortCodes
    rw [show 12*(H+1)=6+H+(11*H+6) by omega,
      words_add (by omega) (by omega),words_add (by decide) u]
    rfl
  have q := Int.mul_le_mul_of_nonneg_right (show 2*H+1 ≤ 64*words H by omega)
    (show 0 ≤ shortCodes H by omega)
  rw [Int.add_mul,Int.one_mul,← total] at q
  have w : startCost H H ≤ expBound H := by unfold startCost; omega
  have l := Int.mul_le_mul_of_nonneg_left w v
  have z : shortCodes H ≤ expBound H := words_mono (by omega)
  rw [Int.add_mul,Int.one_mul]
  omega

theorem BoundedScore.total (p : BoundedScore M E A E H H (5*H))
    (e : A ⊆ E) (tr : HasTree M E H) :
    n E ≤ (1+n A)*expBound H := by
  have v : BoundedScore M E A E H (border M E E+H) (5*H) := by
    rwa [border_self,Int.zero_add]
  have w := v.marked (sub_refl _) (by rw [border_self]; omega)
    (by rwa [show E \ E = ∅ by sets,con_nil])
  rw [show E ∩ A = A by sets] at w
  exact Int.le_trans w (start_total tr.nonneg (n_nonneg _))

theorem high_score (e : A ⊆ E) (tr : HasTree M E H) (huge : (1+n A)*expBound H < n E) :
    ∃ x, x ∈ E \ A ∧ ∃ l, Trip M E A x E H H l ∧ 5*H < points l := by
  apply Classical.byContradiction
  intro bad
  have t : BoundedScore M E A E H H (5*H) := by
    intro x m l g
    apply Int.le_of_not_gt
    intro big
    apply bad
    refine ⟨x,⟨m,?_⟩,l,g,big⟩
    intro a
    have := tr.nonneg
    cases g with
    | stop => rw [points] at big; omega
    | more o _ _ _ _ => exact o.safe a (o.summ.1 o.mem)
  exact Int.not_lt.mpr (t.total e tr) huge

theorem choose_uniform (e : A ⊆ E) (tr : HasTree M E H)
    (huge : (1+n A)*expBound H < n E) :
    ∃ x, x ∈ E \ A ∧ ∀ N Q, Compatible M N E A Q →
      ∀ t, Rebuild N (E ∪ Q) ((E \ {x}) ∪ Q) (A ∪ Q) t := by
  obtain ⟨x,p,l,g,big⟩ := high_score e tr huge
  exact ⟨x,p,fun _ _ c t => g.uniform (sub_refl _) tr.nonneg tr.nonneg (by omega)
    p.1 p.2 e c t⟩

end Depth.Oracle
