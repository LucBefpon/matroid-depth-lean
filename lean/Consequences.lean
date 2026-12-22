/-
Consequences of the exponential restriction theorem: exponential witnesses,
excluded minors, and restriction-minimal obstructions via the circuit argument.
-/
import Interface
import Obstruction
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H : Nat}

theorem witness_exp (opt : Exact M E d) :
    ∃ V, V ⊆ E ∧ Exact M V d ∧ n V ≤ expBound d := by
  obtain ⟨V,p,w,o⟩ := exponential_local (empty_sub _) opt
  exact ⟨V,p.sub,o,by simpa using w⟩

theorem Critical.exponential (u : Critical M E H) : n E ≤ expBound H := by
  obtain ⟨V,s,o,w⟩ := witness_exp u.1
  by_cases eq : V = E
  · rwa [eq] at w
  obtain ⟨t,l,b⟩ := u.2 V s eq
  have := o.2 t b
  omega

theorem excluded_exp (bad : MinimalMinor M E H) :
    Exact M E ((H+1 : Nat) : Int) ∧ n E ≤ expBound (H+1) := by
  have depth := (short_obstruction bad).1
  have crit : Critical M E (H+1) := by
    refine ⟨depth,?_⟩
    intro X a w
    obtain ⟨j,p,q⟩ := not_sub (show ¬ E ⊆ X from fun r => w (sub_anti a r))
    exact ⟨H,by omega, (bad.2 j p).1.restrict (by sets)⟩
  exact ⟨depth,by simpa using crit.exponential⟩

theorem witness_or_circuit (bad : ¬HasTree M E H) :
    (∃ C, C ⊆ E ∧ Circ M C ∧ (2 : Int)^H < n C) ∨
    ∃ X, X ⊆ E ∧ n X ≤ (2 : Int)^H * expBound (H+1) ∧ ¬HasTree M X H := by
  by_cases c : ∃ C, C ⊆ E ∧ Circ M C ∧ (2 : Int)^H < n C
  · exact Or.inl c
  have cap : Cap M E ((2 : Int)^H) :=
    fun C a b => Int.le_of_not_gt (fun g => c ⟨C,a,b,g⟩)
  obtain ⟨A,B,a,b,dj,no⟩ := some_obstruction bad
  have le := (excluded_exp no).2
  have pos : 1 ≤ (2 : Int)^H := by have := pow_two_bigger H; omega
  obtain ⟨U,s,small,eq⟩ := preserve_minor a b dj cap pos
  right
  refine ⟨A ∪ U,by sets,?_,?_⟩
  · have bound := Int.mul_le_mul_of_nonneg_left le (show 0 ≤ (2 : Int)^H by omega)
    have := n_un A U
    rw [Int.mul_sub,Int.mul_one,Int.mul_comm] at small
    omega
  · intro tr
    have q := tr.contract (sub_right A U)
    rw [show (A ∪ U) \ U = A by sets] at q
    exact no.1 (q.eqOn eq)

theorem minimal_exp (bad : ¬HasTree M E H)
    (min : ∀ X, X ⊆ E → X ≠ E → HasTree M X H) :
    Circ M E ∨ n E ≤ (2 : Int)^H * expBound (H+1) := by
  rcases witness_or_circuit bad with ⟨C,s,c,z⟩|⟨X,s,u,p⟩
  · by_cases e : C = E
    · exact Or.inl (e ▸ c)
    · have := circuit_bound (min C s e) (sub_refl C) c
      omega
  · have eq : X = E := Classical.byContradiction (fun ne => p (min X s ne))
    exact Or.inr (eq ▸ u)

end Depth.Oracle
