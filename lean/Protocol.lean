/-
Finite adaptive oracle procedures. Only a single request can access a
reply. Work on each answer and the lengths of the requests are separate
from the number of calls.
-/
import Threshold
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {β γ δ ρ : Type}

inductive Proc (α ρ β : Type) : Type where
  | done (v : β)
  | ask (xs : List α) (more : ρ → Proc α ρ β)

def Proc.bind (f : Proc α ρ β) (k : β → Proc α ρ γ) : Proc α ρ γ :=
  match f with
  | .done v => k v
  | .ask xs more => .ask xs (fun a => (more a).bind k)

def Proc.run (r : List α → ρ) : Proc α ρ β → β
  | .done v => v
  | .ask xs more => (more (r xs)).run r

def Proc.calls (r : List α → ρ) : Proc α ρ β → Nat
  | .done _ => 0
  | .ask xs more => (more (r xs)).calls r + 1

def Proc.legal (E : S α) : Proc α ρ β → Prop
  | .done _ => True
  | .ask xs more => xs.Nodup ∧ labels xs ⊆ E ∧ ∀ a, (more a).legal E

def Proc.map (f : Proc α ρ β) (g : β → γ) := f.bind (fun x => .done (g x))

def request (xs : List α) : Proc α ρ ρ := .ask xs .done

@[simp] theorem run_bind (r : List α → ρ) (f : Proc α ρ β) (k : β → Proc α ρ γ) :
    (f.bind k).run r = (k (f.run r)).run r := by
  induction f with
  | done => rfl
  | ask xs more ih => simp only [Proc.bind,Proc.run,ih]

@[simp] theorem calls_bind (r : List α → ρ) (f : Proc α ρ β) (k : β → Proc α ρ γ) :
    (f.bind k).calls r = f.calls r + (k (f.run r)).calls r := by
  induction f with
  | done => simp [Proc.bind,Proc.calls,Proc.run]
  | ask xs more ih => simp only [Proc.bind,Proc.run,Proc.calls,ih]; omega

theorem legal_bind {f : Proc α ρ β} {k : β → Proc α ρ γ}
    (a : f.legal E) (b : ∀ v, (k v).legal E) : (f.bind k).legal E := by
  induction f with
  | done v => exact b v
  | ask xs more ih =>
    obtain ⟨nd,s,h⟩ := a
    exact ⟨nd,s,fun v => ih v (h v)⟩

@[simp] theorem run_map (r : List α → ρ) (f : Proc α ρ β) (g : β → γ) :
    (f.map g).run r = g (f.run r) := by simp [Proc.map,Proc.run]

@[simp] theorem calls_map (r : List α → ρ) (f : Proc α ρ β) (g : β → γ) :
    (f.map g).calls r = f.calls r := by simp [Proc.map,Proc.calls]

@[simp] theorem run_one (r : List α → ρ) (xs : List α) : (request xs).run r = r xs := rfl

@[simp] theorem calls_one (r : List α → ρ) (xs : List α) : (request xs).calls r = 1 := rfl

def queryList (p : δ → Proc α ρ β) : List δ → Proc α ρ (List β)
  | [] => .done []
  | x::xs => (p x).bind fun out => (queryList p xs).map (fun tail => out :: tail)

@[simp] theorem run_list (r : List α → ρ) (p : δ → Proc α ρ β) (ys : List δ) :
    (queryList p ys).run r = ys.map (fun i => (p i).run r) := by
  induction ys with
  | nil => rfl
  | cons x ys ih => simp [queryList,ih]

theorem calls_list (r : List α → ρ) (p : δ → Proc α ρ β) (ys : List δ)
    (c : Nat) (lim : ∀ i, i ∈ ys → (p i).calls r ≤ c) :
    (queryList p ys).calls r ≤ ys.length * c := by
  induction ys with
  | nil => simp [queryList,Proc.calls]
  | cons i ys ih =>
    have h := ih (fun j m => lim j (List.mem_cons_of_mem _ m))
    have v := lim i List.mem_cons_self
    simp only [queryList,calls_bind,calls_map,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

end Depth.Oracle.Run
