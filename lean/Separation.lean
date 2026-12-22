/-
Rows can separate a new column from a set exactly when the column
gives a new independent condition. Develop the rank directly from
these tests, over an arbitrary field, including finite fields.
-/
import ListSets
set_option autoImplicit false
namespace Depth.Oracle.Linear
open Depth.Oracle.Run
open Lean.Grind
variable {α K : Type} [Field K]
variable {G H J : List (α → K)} {u v w : α → K}
variable {xs ys zs : List α} {x y z : α}
variable {A B C D E X Y Z P Q : S α}

abbrev Sheet (α K : Type) := List (α → K)

def plus (u : α → K) (c : K) (v : α → K) : α → K := fun x => u x + c * v x
def times (c : K) (v : α → K) : α → K := fun x => c * v x
def zeroRow : α → K := fun _ => 0

inductive Span (G : Sheet α K) : (α → K) → Prop where
  | zero : Span G zeroRow
  | row {u : α → K} (mem : u ∈ G) : Span G u
  | add {u v : α → K} (a : Span G u) (c : K) (b : Span G v) : Span G (plus u c v)

def Vanish (u : α → K) (A : S α) : Prop := ∀ ⦃x⦄, x ∈ A → u x = 0

def Cuts (G : Sheet α K) (A : S α) (H : Sheet α K) : Prop :=
  ∀ v, Span H v ↔ Span G v ∧ Vanish v A

def Gain (G : Sheet α K) (A : S α) (x : α) : Prop :=
  ∃ v, Span G v ∧ Vanish v A ∧ v x ≠ 0

theorem Span.smul (uG : Span G u) (c : K) : Span G (times c u) := by
  have e : times c u = plus zeroRow c u := by
    funext i
    simp only [times,plus,zeroRow]
    grind
  rw [e]
  exact Span.zero.add c uG

theorem Span.transport (a : Span G u) (f : ∀ v, v ∈ G → Span H v) : Span H u := by
  induction a with
  | zero => exact .zero
  | row mem => exact f _ mem
  | add _ c _ l r => exact l.add c r

theorem Span.behead (a : Span G u) (v : α → K) : Span (v :: G) u :=
  a.transport (fun _ h => .row (List.mem_cons_of_mem v h))

theorem Vanish.shrink (a : Vanish v A) (s : B ⊆ A) : Vanish v B :=
  fun _ i => a (s i)

theorem Vanish.empty (v : α → K) : Vanish v ∅ :=
  fun _ m => False.elim m

theorem Vanish.join (a : Vanish u A) (b : Vanish u B) : Vanish u (A ∪ B) :=
  fun _ m => Or.elim m (fun h => a h) (fun h => b h)

theorem vanish_one : Vanish u {x} ↔ u x = 0 := by
  constructor
  · exact fun a => a rfl
  · intro p y h
    rwa [mem_one.mp h]

theorem Vanish.add (a : Vanish u A) (c : K) (b : Vanish v A) :
    Vanish (plus u c v) A := by
  intro i m
  rw [plus,a m,b m]
  grind

theorem Span.vanish (a : Span G u) (all : ∀ v, v ∈ G → Vanish v A) : Vanish u A := by
  induction a with
  | zero => exact fun _ _ => rfl
  | row mem => exact all _ mem
  | add _ c _ l r => exact l.add c r

theorem Cuts.initial (G : Sheet α K) : Cuts G ∅ G :=
  fun _ => ⟨fun s => ⟨s,Vanish.empty _⟩,fun s => s.1⟩

theorem Cuts.join (a : Cuts G A H) (b : Cuts H B J) : Cuts G (A ∪ B) J := by
  intro v
  rw [b v,a v]
  exact ⟨fun p => ⟨p.1.1,p.1.2.join p.2⟩,
    fun p => ⟨⟨p.1,p.2.shrink (sub_left _ _)⟩,p.2.shrink (sub_right _ _)⟩⟩

theorem Cuts.gain (a : Cuts G A H) : Gain H B x ↔ Gain G (A ∪ B) x := by
  constructor
  · rintro ⟨v,h,b,k⟩
    obtain ⟨f,g⟩ := (a v).mp h
    exact ⟨v,f,g.join b,k⟩
  rintro ⟨v,h,b,k⟩
  exact ⟨v,(a v).mpr ⟨h,b.shrink (sub_left _ _)⟩,b.shrink (sub_right _ _),k⟩

theorem Gain.shrink (a : Gain G A x) (s : B ⊆ A) : Gain G B x := by
  obtain ⟨v,h,g,p⟩ := a
  exact ⟨v,h,g.shrink s,p⟩

theorem Gain.outside (a : Gain G A x) : x ∉ A := by
  obtain ⟨v,_,h,k⟩ := a
  exact fun m => k (h m)

theorem Gain.unit (a : Gain G A x) : ∃ v, Span G v ∧ Vanish v A ∧ v x = 1 := by
  obtain ⟨v,h,g,p⟩ := a
  refine ⟨times (v x)⁻¹ v,h.smul _,?_,Field.inv_mul_cancel p⟩
  intro i m
  rw [times,g m]
  grind

theorem Gain.exchange (a : Gain G A y) (b : Gain G (A ∪ {y}) x) :
    Gain G (A ∪ {x}) y := by
  obtain ⟨u,h,f,k⟩ := a
  obtain ⟨v,g,t,e⟩ := b.unit
  refine ⟨plus u (-u x) v,h.add _ g,?_,?_⟩
  · refine (f.add _ (t.shrink (sub_left _ _))).join (vanish_one.mpr ?_)
    rw [plus,e]
    grind
  · have z := t (show y ∈ A ∪ {y} from Or.inr rfl)
    rw [plus,z]
    grind

end Depth.Oracle.Linear
