/-
A global strict deletion. The interface rank test transfers the local
certificate to the input, including when the depth threshold is false.
-/
import FindOmission
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {Q : S α}
variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}


theorem Allowed.sub (a : Allowed M E A H X) : X ⊆ E := by
  obtain ⟨B,I,F,i,g,_,m,_,rfl⟩ := a.data
  exact sub_trans (g.comp i m).1.1 (sub_sd _ _)

theorem Allowed.nonempty (a : Allowed M E A H X) : X ≠ ∅ := by
  obtain ⟨B,I,F,i,g,_,m,_,rfl⟩ := a.data
  exact (g.comp i m).2.1

theorem Allowed.strict (a : Allowed M E A H X) : n (E \ X) < n E := by
  rw [n_sd a.sub]
  have := n_pos a.nonempty
  omega

theorem Allowed.transfer (a : Allowed M E A H X) (c : Compatible M N E A Q) :
    Allowed N (E ∪ Q) ∅ H X := by
  obtain ⟨B,I,F,i,g,v,m,can,e⟩ := a.data
  exact ⟨_,_,_,i,g.transfer v c,empty_sub _,m,g.ready_transfer v c can,e⟩

theorem Box.globalize (p : Box M E H us ys) (cut : Allowed M (labels ys) (labels us) H X) :
    Allowed M E ∅ H X := by
  have fit := compatible_extension (show Disj (labels ys) (E \ labels ys) from (sd_disj _ _).sym)
    (EqOn.refl M (labels ys)) p.rank (empty_sub _)
  rw [con_nil,sd_empty] at fit
  have v := cut.transfer fit
  rwa [split_un' p.sub] at v

variable [DecidableEq α]

def shrink (r : List α → Int) (xs : List α) (H : Nat) : Option (List α) :=
  match window r xs H with
  | none => none
  | some (us,ys) => omitOne r H ys us

theorem shrink_safe (q : SoundRank M (labels xs) r)
    (c : shrink r xs H = some zs) :
    zs.Nodup ∧ Allowed M (labels xs) ∅ H (labels zs) ∧ (zs.length : Int) ≤ limit H := by
  unfold shrink at c
  split at c
  · contradiction
  · next us ys w =>
    have place := window_safe q w
    obtain ⟨z,cut⟩ := omit_safe (q.restrict place.sub) place.nd c
    exact ⟨z,place.globalize cut,by rw [← labels_count z]; exact Int.le_trans (n_mono cut.sub) place.bound⟩

theorem shrink_exists (q : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (tr : HasTree M (labels xs) H) (big : trigger H < n (labels xs)) :
    ∃ zs, shrink r xs H = some zs := by
  obtain ⟨us,ys,eq⟩ := window_exists q nd tr big
  have b := window_safe q eq
  rw [shrink,eq]
  exact omit_exists (q.restrict b.sub) b.nd (tr.restrict b.sub) b.base b.large

end Depth.Oracle.Run
