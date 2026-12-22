/-
Offer a level using the layers of the current class of components.
The reserve may use all other sufficiently tall members of this class.
-/
import Forward
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {a b c r s p q : Int} {f : S α → Int} {Dg ℓ : α → Int}


structure Band (M : Mat α) (E X I J : S α) (F : α → S α)
    (Dg ℓ : α → Int) (h c : Int) : Prop where
  sub : X ⊆ E
  parts : Parts M E (E \ X) I F
  inclass : J ⊆ I
  gap : ∀ i, i ∈ J → border M E X - border M E (F i) = c
  opt : ∀ i, i ∈ J → Exact (M ／ (E \ X)) (F i) (Dg i) ∧ Dg i ≤ h
  nn : 0 ≤ c
  layers : Layering (excess M (E \ X) F) I J Dg ℓ c

theorem Parts.component (v : Parts M E (E \ X) I F) (s : X ⊆ E) (q : i ∈ I) :
    Comp (M ／ (E \ X)) X (F i) := by
  have u := v.comp i q
  rwa [show E \ (E \ X) = X by sets] at u

theorem band_exists (v : Parts M E (E \ X) I F) (s : X ⊆ E) (u : J ⊆ I)
    (tr : HasTree (M ／ (E \ X)) X h) (z : 0 ≤ c)
    (same : ∀ i, i ∈ J → border M E X - border M E (F i) = c) :
    ∃ Dg ℓ, Band M E X I J F Dg ℓ h c := by
  have a : ∀ i, ∃ k, i ∈ J → Exact (M ／ (E \ X)) (F i) k ∧ 0 ≤ k ∧ k ≤ h := by
    intro i
    by_cases g : i ∈ J
    · obtain ⟨k,p⟩ := (tr.restrict (v.component s (u g)).1.1).minimum
      exact ⟨k,fun _ => p⟩
    exact ⟨0,fun y => False.elim (g y)⟩
  let depth := fun i => Classical.choose (a i)
  have dp : ∀ i, i ∈ J → Exact (M ／ (E \ X)) (F i) (depth i) ∧ 0 ≤ depth i ∧ depth i ≤ h :=
    fun i => Classical.choose_spec (a i)
  have bound := v.all_excess (sub_refl _)
  rw [show E \ (E \ X) = X by sets] at bound
  have eq (i : α) (g : i ∈ J) : excess M (E \ X) F {i} = border M E X - c := by
    rw [v.single_excess (u g)]
    have := same i g
    omega
  obtain ⟨ℓ,w⟩ := slice_layers v.weight u eq z (by omega) (Dg:=depth) (h:=h)
    (fun i b => (dp i b).2)
  exact ⟨depth,ℓ,s,v,u,same,fun i g => ⟨(dp i g).1,(dp i g).2.2⟩,z,w⟩

theorem Band.offer (v : Band M E X I J F Dg ℓ h c) (free : Disj A X)
    (g : j ∈ J) (p : 0 < award c h (Dg j) (ℓ j)) (m : x ∈ F j) :
    Offered M E A x (sideTier X (F j) h (border M E X) (border M E (F j))
      (award c h (Dg j) (ℓ j))) := by
  have a := v.opt j g
  have b := award_pos v.nn (v.layers.nn _ g) a.2 p
  refine ⟨v.sub,free,m,Int.le_refl _,rfl,p,F,I,otherHigh J Dg j,j,Dg j,v.parts,v.inclass g,
    rfl,a.1,a.2,fun _ u => ⟨v.inclass u.1.1,u.1.2⟩,v.layers.some j g b.1,?_,?_,?_⟩
  · intro i u
    change border _ _ _ = border _ _ (F j)
    have := v.gap i u.1.1
    have := v.gap j g
    omega
  · intro i u
    have k := v.opt i u.1.1
    exact ⟨Dg i,k.1,u.2,k.2⟩
  intro P Q f₁ f₂ y z
  have k := v.layers.many j g P Q f₁ f₂ (fun u => Or.elim u y z)
  simp only [sideTier,Tier.c,v.gap j g]
  exact Int.lt_of_lt_of_le b.2 k

theorem Band.charged (v : Band M E X I J F Dg ℓ h c) (free : Disj A X)
    (p : BoundedScore M E A X h (border M E X+h) s) (g : i ∈ J) :
    BoundedScore M E A (F i) h (border M E (F i)+h) (s-award c h (Dg i) (ℓ i)) := by
  have cmp := v.parts.component v.sub (v.inclass g)
  refine p.focus v.sub cmp (by have := v.nn; have := v.gap i g; omega) ?_
  exact fun y _ m => v.offer free g y m


def limitBits (M : Mat α) (E X : S α) (h s : Int) :=
  wordBudget (border M E X + h) h s

def FitsWords (M : Mat α) (E A : S α) (h : Int) :=
  ∀ (Y : S α) (g w : Int), g < h → Y ⊆ E → Disj A Y → HasTree (M ／ (E \ Y)) Y g →
    BoundedScore M E A Y g (border M E Y+g) w → n Y ≤ words (limitBits M E Y g w)

theorem Band.per (v : Band M E X I J F Dg ℓ h c) (free : Disj A X)
    (p : BoundedScore M E A X h (border M E X+h) s) (g : i ∈ J)
    (ih : FitsWords M E A h) :
    tierBits c (ℓ i) ≤ limitBits M E X h s ∧
    n (F i) ≤ words (limitBits M E X h s - tierBits c (ℓ i)+1) := by
  have cmp := v.parts.component v.sub (v.inclass g)
  have opt := v.opt i g
  have step := v.charged free p g
  have remaining := step.nn cmp.2.1
  have u := sub_trans cmp.1.1 v.sub
  have eq := v.gap i g
  have dn := opt.1.1.nonneg
  have up := opt.2
  have budget : tierBits c (ℓ i) ≤ limitBits M E X h s := by
    have := border_nn M u
    exact wordBudget_final (by omega) (by omega) dn (by omega)
  refine ⟨budget,?_⟩
  by_cases b : n (F i) ≤ 1
  · exact Int.le_trans b (words_pos _)
  obtain ⟨Y,Z,k,dj,both,left,right⟩ := cut_pair v.sub cmp opt.1 (by omega)
  have bound (W : S α) (w : CutBelow M E (F i) W (Dg i) k) :
      n W ≤ words (limitBits M E X h s - tierBits c (ℓ i)) := by
    have sub := sub_trans w.sub u
    have nn := w.step
    have prior := w.descend u up step
    have old := ih W _ _ (by omega) sub (free.shrink (sub_refl _) (sub_trans w.sub cmp.1.1))
      w.tree prior
    have gap := w.outer u
    have z : tierBits c (ℓ i) +
        limitBits M E W (Dg i-k) (s-award c h (Dg i) (ℓ i)) ≤ limitBits M E X h s :=
      wordBudget_step (by omega) (by omega) up
    exact Int.le_trans old (words_mono (by omega))
  have l := bound _ left
  have r := bound _ right
  rw [words_succ (by omega),← both,dj.add]
  omega

theorem BoundedScore.unmarked {h s : Int} {X : S α}
    (p : BoundedScore M E A X h (border M E X+h) s)
    (e : X ⊆ E) (free : Disj A X) (tr : HasTree (M ／ (E \ X)) X h) :
    n X ≤ words (limitBits M E X h s) := by
  by_cases z : X = ∅
  · rw [z,n_zero]
    have := words_pos (limitBits M E ∅ h s)
    omega
  have hh := tr.nonneg
  have bs := p.nn z
  have w := border_nn M e
  have nn : 0 ≤ limitBits M E X h s := by unfold limitBits wordBudget; omega
  obtain ⟨I,F,parts,cov⟩ := component_list M (sub_sd E X)
  rw [show E \ (E \ X) = X by sets] at cov
  let gap := fun i => border M E X - border M E (F i)
  change n X ≤ _
  have top : n (joined F I) ≤ words (limitBits M E X h s - 0) := by
    apply group_code gap F nn
    · intro i m
      have := border_piece e (parts.component e m).1
      unfold gap
      omega
    intro c lo ne
    obtain ⟨Dg,ℓ,v⟩ := band_exists parts e (J:=groupAt I gap c) (fun _ u => u.1)
      tr lo (fun _ u => u.2)
    apply v.layers.code lo ne
    intro i m
    apply v.per free p m
    intro Y d t lt sub safe done small
    exact small.unmarked sub safe done
  rwa [cov,Int.sub_zero] at top
termination_by h.toNat
decreasing_by have := done.nonneg; omega

end Depth.Oracle
