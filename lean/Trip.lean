/-
A sequence of active levels. The relative boundary of the next side
is bounded in the previous private matroid. The witness data concern
only the local rank and the original choice of the missing label.
-/
import Payment
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}


theorem border_cost (M : Mat α) (u : X ⊆ E) :
    border M E X = edgeCost M E X := by
  unfold border loss edgeCost
  rw [con_r,split_un u]

theorem border_nested (M : Mat α) (s : X ⊆ E) (u : Y ⊆ X) :
    border M E Y ≤ border M E X + border (M ／ (E \ X)) X Y := by
  have w := side_cost M s (sd_disj X Y).sym (split_un' u)
  rw [border_cost M s,border_cost M (sub_trans u s)]
  unfold connect at w
  rw [split_un' u] at w
  unfold border loss
  omega

theorem side_loss_id (M : Mat α) (s : X ⊆ E) (u : Y ⊆ X) :
    loss (M ／ (E \ X)) X Y = loss M E Y := by
  unfold loss
  rw [con_r,con_r,split_un s,show E \ X ∪ (X \ Y) = E \ Y by sets]
  omega

theorem border_wall (M : Mat α) (u : B ⊆ E) (s : X ⊆ E \ B) :
    border (M ／ B) (E \ B) X = border M E X - shared M B X := by
  have h := side_loss_id M (sub_sd E B) s
  rw [show E \ (E \ B) = B by sets] at h
  unfold border shared
  rw [h]
  omega

theorem border_piece (s : X ⊆ E) (u : Summ (M ／ (E \ X)) X Y) :
    border M E Y ≤ border M E X := by
  have w := border_nested M s u.1
  rw [(border_summ u.1).mpr u] at w
  omega

structure Tier (α : Type) where
  side : S α
  focus : S α
  h : Int
  b : Int
  a : Int
  score : Int

def Tier.c (z : Tier α) := z.b - z.a
def Tier.r (z : Tier α) := z.b + z.h
def Tier.next (z : Tier α) := z.a + z.h
def Tier.price (z : Tier α) := 2*z.r + z.h
def Tier.left (z : Tier α) := 2*z.next + z.h

/-- Indices H are entire high components from earlier layers. -/
structure Choices (M : Mat α) (E : S α) (z : Tier α) (F : α → S α)
    (I H : S α) (j : α) (d : Int) : Prop where
  parts : Parts M E (E \ z.side) I F
  index : j ∈ I
  label : F j = z.focus
  heights : Exact (M ／ (E \ z.side)) (F j) d
  upper : d ≤ z.h
  high : H ⊆ I \ {j}
  some : H ≠ ∅
  level : ∀ i, i ∈ H → border M E (F i) = z.a
  tall : ∀ i, i ∈ H → ∃ k, Exact (M ／ (E \ z.side)) (F i) k ∧ d ≤ k ∧ k ≤ z.h
  many : ∀ P Q, Flat (excess M (E \ z.side) F) I P → Flat (excess M (E \ z.side) F) I Q →
    j ∉ P → j ∉ Q → (z.c+1)*(z.score+z.c+(z.h-d)+1) < n (H \ (P ∪ Q))

structure Offered (M : Mat α) (E A : S α) (x : α) (z : Tier α) : Prop where
  sub : z.side ⊆ E
  safe : Disj A z.side
  mem : x ∈ z.focus
  whole : border M E z.side ≤ z.b
  level : border M E z.focus = z.a
  pos : 0 < z.score
  supply : ∃ F I H j d, Choices M E z F I H j d

variable {z : Tier α} {r : Int} {l : List (Tier α)}

theorem Offered.summ (u : Offered M E A x z) :
    Summ (M ／ (E \ z.side)) z.side z.focus := by
  obtain ⟨_,_,_,_,_,k⟩ := u.supply
  have e := (k.parts.comp _ k.index).1
  rwa [k.label,show E \ (E \ z.side) = z.side by have := u.sub; sets] at e

theorem Offered.cc (u : Offered M E A x z) : 0 ≤ z.c ∧ z.next ≤ z.r ∧ 0 ≤ z.h := by
  have := border_piece u.sub u.summ
  have := u.whole
  have := u.level
  obtain ⟨_,_,_,_,_,k⟩ := u.supply
  have := k.heights.1.nonneg
  have := k.upper
  unfold Tier.c Tier.next Tier.r
  omega

theorem Offered.nn (u : Offered M E A x z) : 0 ≤ z.a ∧ 0 ≤ z.b ∧ 0 ≤ z.next := by
  have := border_nn M (sub_trans u.summ.1 u.sub)
  have := u.level
  have := u.cc
  simp only [Tier.next,Tier.c] at *
  omega

inductive Trip (M : Mat α) (E A : S α) (x : α) :
    S α → Int → Int → List (Tier α) → Prop where
  | stop (X : S α) (h r : Int) : Trip M E A x X h r []
  | more {X : S α} {h r : Int} {z : Tier α} {l : List (Tier α)} (offer : Offered M E A x z)
      (inX : z.side ⊆ X) (bound : border (M ／ (E \ X)) X z.side + z.h ≤ h)
      (pay : z.r ≤ r) (rest : Trip M E A x z.focus z.h z.next l) :
      Trip M E A x X h r (z::l)

def credit : List (Tier α) → Int
  | [] => 0
  | z::l => min z.left (z.score + credit l)

def points : List (Tier α) → Int
  | [] => 0
  | z::l => z.score + points l

theorem Trip.available (g : Trip M E A x X h r l) (u : 0 ≤ h) (v : 0 ≤ r) :
    credit l ≤ 2*r+h := by
  cases g with
  | stop => rw [credit]; omega
  | @more X h r z l a s b p _ =>
    have := border_nn (M ／ (E \ X)) s
    have := a.cc
    rw [credit]
    unfold Tier.left
    omega

/-- If no active suffix can finance the walk, the total is small. -/
theorem Trip.start (g : Trip M E A x X h r l) (v : 0 ≤ r) :
    points l ≤ credit l + 2*r ∨
      ∃ z l', z.h ≤ h ∧ Offered M E A x z ∧ Trip M E A x z.focus z.h z.next l' ∧
        z.price ≤ z.score + credit l' := by
  induction g with
  | stop => left; rw [credit,points]; omega
  | @more X h r z l a u v p g ih =>
    have time : z.h ≤ h := by have := border_nn (M ／ (E \ X)) u; omega
    rcases ih a.nn.2.2 with t|t
    · by_cases b : z.price ≤ z.score + credit l
      · exact Or.inr ⟨z,l,time,a,g,b⟩
      left
      have := a.cc
      rw [credit,points]
      unfold Tier.price at b
      unfold Tier.left
      omega
    obtain ⟨w,f,q,s⟩ := t
    exact Or.inr ⟨w,f,Int.le_trans q time,s⟩

end Depth.Oracle
