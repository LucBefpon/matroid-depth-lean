/-
A path of basis labels separates two sides spanned by their own
basis labels. The separation survives arbitrary restrictions inside
and outside, even if these remove some of the original basis.
-/
import Protected
import Exchange
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H : Nat}

theorem covered_by (sub : D ⊆ X)
    (each : ∀ i, i ∈ X → M (D ∪ {i}) = M D) : M X = M D := by
  induction X using WellFounded.induction (measure (fun (z : S α) => (n z).toNat)).wf with
  | h X ih =>
    by_cases eq : X ⊆ D
    · rw [sub_anti eq sub]
    obtain ⟨i,p,y⟩ := not_sub eq
    have q : D ⊆ X \ {i} := by sets
    have m := M.span_mono q (each i p)
    rw [split_one p] at m
    rw [m]
    exact ih (X \ {i}) (by
        change (n (X \ {i})).toNat < (n X).toNat
        have := n_erase p
        have := n_nonneg (X \ {i})
        omega) q (fun j z => each j z.1)

def Covered (M : Mat α) (D P : S α) :=
  ∀ i, i ∈ P → M ((D ∩ P) ∪ {i}) = M (D ∩ P)

theorem path_skew (b : Basis M (P ∪ Q) D) (e : P ∩ Q = U)
    (p : Covered M D P) (q : Covered M D Q) :
    Skew (M ／ U) P Q := by
  have left := covered_by (show D ∩ P ⊆ P by sets) p
  have right := covered_by (show D ∩ Q ⊆ Q by sets) q
  have ps := b.2.1.sub (show D ∩ P ⊆ D by sets)
  have qs := b.2.1.sub (show D ∩ Q ⊆ D by sets)
  have us := b.2.1.sub (show D ∩ U ⊆ D by sets)
  have mu := M.mono (show D ∩ U ⊆ U by sets)
  have val := n_add (D ∩ P) (D ∩ Q)
  have ds := b.1
  rw [show (D ∩ P) ∪ (D ∩ Q) = D by sets,show (D ∩ P) ∩ (D ∩ Q) = D ∩ U by sets] at val
  have := b.size
  have h := M.sm P Q
  rw [e] at h
  unfold Indep at ps qs us
  unfold Skew
  rw [con_r,con_r,con_r,show U ∪ P = P by sets,show U ∪ Q = Q by sets,
    show U ∪ (P ∪ Q) = P ∪ Q by sets]
  omega

theorem merge_lift (b : Basis M (P ∪ Q) D) (e : P ∩ Q = U)
    (p : Covered M D P) (q : Covered M D Q)
    (path : U ⊆ X) (s : X ⊆ P) (tr : HasTree M X H) :
    ∃ Z, U ⊆ Z ∧ Z ⊆ X ∧ n Z ≤ (1+n U) * wholeBound H ∧
      ∀ Y, Y ⊆ Q \ U → ∀ t, t ≤ (H : Int) → Lifts M (Z ∪ Y) (X ∪ Y) t := by
  obtain ⟨Z,u,x,sz,keep⟩ := protected_extension tr path
  refine ⟨Z,u,x,sz,?_⟩
  intro Y y t h
  have val := skew_iff.mp ((path_skew b e p q).sub s (sub_trans y (sub_sd _ _)))
  rw [con_con,un_of_sub path] at val
  have ans := keep M Y ∅ (by sets) (empty_sub _) (EqOn.refl M X) val.symm t h
  rw [con_nil,sd_empty] at ans
  exact ans

end Depth.Oracle
