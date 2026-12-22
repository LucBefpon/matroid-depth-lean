/-
Local capacity inequalities for relocating a moving group into a visible tree.
-/
import Visible
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

/-- The conclusion of a reconstruction with visible rank N. -/
structure RoomTree (M N : Mat α) (E V R : S α) (F : α → S α) (t : Int) : Prop where
  lam : Lam R F
  fit : ∀ i, i ∈ R → F i ⊆ E
  size : n R = M E - (M V - N V)
  test : ∀ i, i ∈ R → n (below R F (F i)) ≤ roomBound M N E V (E \ F i)
  short : Short E R F t

/-- The output tree is fixed before one knows the visible rank. -/
def CommonTree (M : Mat α) (E V A R : S α) (F : α → S α) (t : Int) :=
  ∃ U G, ∀ N, Visible M N E V A → Valid N V R F → RoomTree M N E V U G t

theorem CommonTree.shrink (c : CommonTree M E V B R F t) (u : A ⊆ B) (s : B ⊆ V) :
    CommonTree M E V A R F t := by
  obtain ⟨U,G,p⟩ := c
  exact ⟨U,G,fun N v => p N (v.bigger u s)⟩

/-- The unreconstructed labels are E ∖ V, the protected ones A. -/
structure Rebuild (M : Mat α) (E V A : S α) (h : Int) : Prop where
  base : A ⊆ V
  sub : V ⊆ E
  recover : ∀ N, Visible M N E V A → ∀ t, t ≤ h → HasTree N V t →
    ∃ R F, RoomTree M N E V R F t

theorem RoomTree.share (f : RoomTree M N E V R F t)
    (g : Visible M N E V A) : Share M E R F := by
  apply share_of_tests f.lam
  intro i a
  exact Int.le_trans (f.test i a) (g.allow _)

theorem RoomTree.tree (f : RoomTree M M E V R F t) (s : V ⊆ E) :
    HasTree M E t := by
  have := f.size
  exact ⟨R,F,⟨f.lam,by omega,f.share (visible_id (sub_refl _) s)⟩,f.short⟩

theorem Rebuild.tree (a : Rebuild M E V A h) (e : t ≤ h) (f : HasTree M V t) :
    HasTree M E t := by
  obtain ⟨R,F,w⟩ := a.recover M (visible_id a.base a.sub) t e f
  exact w.tree a.sub

theorem Rebuild.exact (a : Rebuild M E V A h) (opt : Exact M E d) (e : d ≤ h) :
    Exact M V d := by
  refine ⟨opt.1.restrict a.sub,?_⟩
  intro i f
  by_cases w : i ≤ h
  · exact opt.2 i (a.tree w f)
  omega

end Depth.Oracle
