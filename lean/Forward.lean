/-
A score bound descends into every component. Taking a scored component
uses that many points and leaves the same height for its private split.
-/
import Code
import Open
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {a b c r s p q : Int} {f : S α → Int} {Dg ℓ : α → Int}

variable {h' r' : Int} {l : List (Tier α)}

theorem border_self (M : Mat α) (X : S α) : border M X X = 0 :=
  (border_summ (sub_refl X)).mpr (Components.summ_self _ _)

theorem Trip.enlarge (v : Trip M E A x Y h' r' l) (e : X ⊆ E) (s : Y ⊆ X)
    (k : border (M ／ (E \ X)) X Y + h' ≤ h) (p : r' ≤ r) :
    Trip M E A x X h r l := by
  cases v with
  | stop => exact .stop _ _ _
  | @more _ _ _ z l o u g a tail =>
    refine .more o (sub_trans u s) ?_ (Int.le_trans a p) tail
    have w := border_nested (M ／ (E \ X)) s u
    rw [subside M e s] at w
    omega

def BoundedScore (M : Mat α) (E A X : S α) (h r s : Int) :=
  ∀ x, x ∈ X → ∀ l, Trip M E A x X h r l → points l ≤ s

theorem BoundedScore.nn (v : BoundedScore M E A X h r s) (u : X ≠ ∅) : 0 ≤ s := by
  obtain ⟨x,m⟩ := nonempty.mp u
  exact v x m [] (.stop _ _ _)

theorem BoundedScore.child (v : BoundedScore M E A X h r s) (e : X ⊆ E) (u : Y ⊆ X)
    (k : border (M ／ (E \ X)) X Y + h' ≤ h) (p : r' ≤ r) :
    BoundedScore M E A Y h' r' s :=
  fun x m l g => v x (u m) l (g.enlarge e u k p)

def sideTier (X Y : S α) (h b a t : Int) : Tier α :=
  ⟨X,Y,h,b,a,t⟩

theorem BoundedScore.focus (v : BoundedScore M E A X h (b+h) s)
    (e : X ⊆ E) (cp : Comp (M ／ (E \ X)) X Y) (a' : a ≤ b)
    (offer : 0 < t → ∀ x, x ∈ Y → Offered M E A x (sideTier X Y h b a t)) :
    BoundedScore M E A Y h (a+h) (s-t) := by
  intro x m l g
  by_cases p : 0 < t
  · have w := v x (cp.1.1 m) _ (.more (offer p x m) (sub_refl X)
      (by change border _ X X + h ≤ h; rw [border_self]; omega)
      (Int.le_refl _) g)
    change t + points l ≤ s at w
    omega
  have w := v.child (Y := Y) (r' := a+h) (h' := h) e cp.1.1
    (by rw [(border_summ cp.1.1).mpr cp.1]; omega) (by omega) x m l g
  omega

/-- Private splits use the depth d of the component, even if h was larger. -/
structure CutBelow (M : Mat α) (E X Y : S α) (d k : Int) : Prop where
  sub : Y ⊆ X
  step : 0 < k
  cost : border (M ／ (E \ X)) X Y = k
  tree : HasTree (M ／ (E \ Y)) Y (d-k)

theorem CutBelow.outer {k : Int} (c : CutBelow M E X Y d k) (s : X ⊆ E) :
    border M E Y ≤ border M E X + k := by
  have z := border_nested M s c.sub
  rwa [c.cost] at z

theorem CutBelow.descend {k : Int} (p : CutBelow M E X Y d k) (e : X ⊆ E)
    (w : d ≤ h) (g : BoundedScore M E A X h (border M E X + h) s) :
    BoundedScore M E A Y (d-k) (border M E Y+(d-k)) s :=
  g.child e p.sub (by rw [p.cost]; omega) (by have := p.outer e; omega)

theorem cut_pair (e : X ⊆ E) (cp : Comp (M ／ (E \ X)) X D)
    (opt : Exact (M ／ (E \ X)) D d) (big : 1 < n D) :
    ∃ Y Z k, Disj Y Z ∧ Y ∪ Z = D ∧
      CutBelow M E D Y d k ∧ CutBelow M E D Z d k := by
  have c := sub_trans cp.1.1 e
  have eq := (summ_side e cp.1).symm
  have conn := (comp_eqOn ⟨Components.summ_self _ _,cp.2⟩ eq).2
  obtain ⟨P,Q,p,q,dj,part,left,right⟩ := split_witness (opt.1.eqOn eq) big
  let k := connect (M ／ (E \ D)) P Q
  have kp : 0 < k := positive_split conn p q dj part
  have u : P ⊆ D := by sets
  have v : Q ⊆ D := by sets
  have lc := subside M c u
  have rc := subside M c v
  have du : D \ P = Q := by sets
  have dv : D \ Q = P := by sets
  rw [du] at lc
  rw [dv] at rc
  rw [lc] at left
  rw [rc] at right
  refine ⟨P,Q,k,dj,part,⟨u,kp,?_,left⟩,⟨v,kp,?_,right⟩⟩ <;>
    unfold k border loss connect <;> rw [part] <;> first | rw [du]; omega | rw [dv]; omega

end Depth.Oracle
