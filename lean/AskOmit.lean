/-
Cost and validity of a strict deletion. The entire pair search runs on
one table. Its size bound applies to a guarded region at any threshold.
-/
import AskWindow
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

def localCap (H : Nat) : Nat := 2^(limit H).toNat

theorem cap_le {m H : Nat} (q : (m : Int) ≤ limit H) : 2^m ≤ localCap H :=
  Nat.pow_le_pow_right (by decide) (by omega)

variable [DecidableEq α] {H : Nat}

def queryChosen (H : Nat) : Option (List α × List α) → RProc α (Option (List α))
  | none => .done none
  | some (us,ys) => (localRanks ys).map fun r => omitOne r H ys us

def askShrink (xs : List α) (H : Nat) := (askWindow xs H).bind (queryChosen H)

variable [Ground α] {M : Mat α} {r : List α → Int}

theorem shrink_calls (q : SoundRank M (labels xs) r) (H : Nat) :
    (askShrink xs H).calls r ≤ xs.length + xs.length * xs.length + 4 + localCap H := by
  rw [askShrink,calls_bind]
  apply Nat.add_le_add (window_calls _ _ _)
  cases e : (askWindow xs H).run r with
  | none => exact Nat.zero_le _
  | some z =>
    obtain ⟨us,ys⟩ := z
    have p := askWindow_safe q e
    rw [queryChosen,calls_map]
    exact Nat.le_trans (local_count _ _) (cap_le (by rw [← labels_count p.nd]; exact p.bound))

theorem askShrink_safe (q : SoundRank M (labels xs) r)
    (w : (askShrink xs H).run r = some zs) :
    zs.Nodup ∧ Allowed M (labels xs) ∅ H (labels zs) ∧ (zs.length : Int) ≤ limit H := by
  rw [askShrink,run_bind] at w
  cases e : (askWindow xs H).run r with
  | none => rw [e] at w; contradiction
  | some z =>
    obtain ⟨us,ys⟩ := z
    have p := askWindow_safe q e
    rw [e,queryChosen,run_map] at w
    obtain ⟨s,f⟩ := omit_safe (sampled q p.sub) p.nd w
    exact ⟨s,p.globalize f,by rw [← labels_count s]; exact Int.le_trans (n_mono f.sub) p.bound⟩

theorem askShrink_exists (q : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (tr : HasTree M (labels xs) H) (big : trigger H < n (labels xs)) :
    ∃ zs, (askShrink xs H).run r = some zs := by
  obtain ⟨us,ys,e⟩ := askWindow_exists q nd tr big
  have p := askWindow_safe q e
  rw [askShrink,run_bind,e,queryChosen,run_map]
  exact omit_exists (sampled q p.sub) p.nd (tr.restrict p.sub) p.base p.large

end Depth.Oracle.Run
