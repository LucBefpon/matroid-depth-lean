/-
Data available at a single active level for a given visible tree.
Each level supplies charges that work for every possible assignment
of the hidden rank supporting the prescribed visible tree.
-/
import Trip
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {z : Tier α} {h₀ r₀ r h' D₀ : Int} {l : List (Tier α)}
variable {O S' K' L' T' B' U' J' : S α}

structure Scene (M N : Mat α) (E A V : S α) (x : α) (R : S α)
    (F G : α → S α) (t : Int) : Prop where
  vis : Visible M N E V A
  scope : V = E \ {x}
  old : Forest R F G
  va : Share N V R F
  sh : Short V R F t
  fit : ∀ i, i ∈ R → F i ⊆ V

theorem Scene.used (a : Scene M N E A V x R F G t) (i) (m : i ∈ R) : F i ≠ ∅ := by
  obtain ⟨y,_,f⟩ := a.va.edge_hits m
  exact nonempty_of f

/-- O are reserved labels, I may supply marks. X is the anchor. -/
structure Parcel (M : Mat α) (E A V R : S α) (F G : α → S α) (t : Int)
    (z : Tier α) (P X O I : S α) : Prop where
  path : Path R G P
  short : n P ≤ max 0 (t-z.h)
  anchor : X ⊆ O
  inside : X ⊆ cone V F P
  level : border M E X = z.a
  piece : Summ (M ／ (E \ z.side)) z.side X
  scope : O ∪ I ⊆ z.side
  dj : Disj O I
  skips : Disj (O ∪ I) z.focus
  bd : border M E (z.focus ∪ (O ∪ I)) ≤ z.b
  full : shared M (E \ (z.focus ∪ (O ∪ I))) O = border M E (z.focus ∪ (O ∪ I))
  target : Summ (M ／ (E \ (z.focus ∪ (O ∪ I)))) (z.focus ∪ (O ∪ I)) z.focus
  arm : Summ (M ／ (E \ (z.focus ∪ (O ∪ I)))) (z.focus ∪ (O ∪ I)) X
  tree : HasTree (M ／ (E \ (z.focus ∪ (O ∪ I)))) (z.focus ∪ (O ∪ I)) (min t z.h)
  safe : ∀ i, i ∈ R → i ∉ P → ¬P ⊆ route R G i →
      border (M ／ (V \ F i)) E (z.focus ∪ (O ∪ I)) = 0
  marks : ∃ p, Estimate R G p ∧ z.score ≤ p.saved P ∧
    ∀ L, Visible M L E V A → ∀ U T, U ⊆ V → A ⊆ U → O ∪ I ⊆ U → T ⊆ R →
      Share L U T F → Allocation L U (U \ I) R T F G p

/-- The existence of these parcels is independent of where the walk begins. -/
def Supplied (M : Mat α) (E A V : S α) (x : α) (R : S α)
    (F G : α → S α) (t h : Int) :=
  ∀ z, Offered M E A x z → z.h ≤ h → ∃ P X O I, Parcel M E A V R F G t z P X O I

theorem Parcel.visible (p : Parcel M E A V R F G t z P X O I)
    (u : Offered M E A x z) (e : V = E \ {x}) :
    O ∪ I ⊆ V := by
  have := p.skips
  have := u.mem
  have := sub_trans p.scope u.sub
  sets

theorem Parcel.fixed (p : Parcel M E A V R F G t z P X O I)
    (u : Offered M E A x z) (a : Scene M N E A V x R F G t) :
    Visible M N E V (E \ (z.focus ∪ (O ∪ I))) := by
  have := u.summ.1
  have := u.mem
  have := p.scope
  have := u.safe
  have := a.scope
  have := a.vis.base
  apply a.vis.bigger <;> sets

theorem border_trans (M : Mat α) (b : B ⊆ E) (s : X ⊆ E \ B) (u : Y ⊆ X) :
    border (M ／ B) (E \ B) Y ≤
       border (M ／ B) (E \ B) X + border (M ／ (E \ X)) X Y := by
  have t := border_nested (M ／ B) s u
  rwa [con_con,show B ∪ ((E \ B) \ X) = E \ X by sets] at t

theorem Parcel.below (p : Parcel M E A V R F G t z P X O I)
    (u : Offered M E A x z) (be : B ⊆ E)
    (prev : D ⊆ E \ B) (s : z.side ⊆ D)
    (old : border (M ／ B) (E \ B) D ≤ h₀-h)
    (eq : border (M ／ (E \ D)) D z.side + z.h ≤ h) :
    border (M ／ B) (E \ B) z.focus ≤ h₀-z.h ∧
    z.a - (h₀-z.h) ≤ shared M B X := by
  have v := sub_trans s prev
  have h₁ := border_trans M be prev s
  have h₂ := border_trans M be v u.summ.1
  have h₃ := border_trans M be v p.piece.1
  rw [(border_summ u.summ.1).mpr u.summ] at h₂
  rw [(border_summ p.piece.1).mpr p.piece,
    border_wall M be (sub_trans p.piece.1 v),p.level] at h₃
  omega

end Depth.Oracle
