/-
The sequence of basis releases, now with the terminal call evaluated
directly from the input rank procedure. Scheduling and compression are
relations. There is no optimality premise on a terminal answer.
-/
import Choices
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable [DecidableEq α] [Ground α]
variable {M : Mat α} {r : List α → Int} {ask : List α → Bool}
variable {h d : Int} {log : List Stage} {k H : Nat}

omit [DecidableEq α] in
theorem SoundRank.restrict (a : SoundRank M E r) (s : X ⊆ E) : SoundRank M X r :=
  fun xs q => a xs (sub_trans q s)

omit [DecidableEq α] in
theorem SoundRank.next (a : SoundRank M E r) (m : x ∈ E) :
    SoundRank (M ／ {x}) (E \ {x}) (Run.reduced r [x]) := by
  have s : labels [x] = {x} := by rw [labels_cons,labels_nil,empty_un]
  have z := a.reduced (xs := [x]) (Y := E \ {x}) (by rw [s]; sets)
  rw [s] at z
  exact z

theorem SoundRank.finish (a : SoundRank M E r) (nd : xs.Nodup)
    (c : Compression M ∅ H E (labels xs) k) (t : HasTree M E H) :
    let answer := dynamicRank r xs
    Exact M E answer.height ∧
    ∃ R F U G, Numbered F answer.rows R ∧ Layout M (labels xs) R F answer.height ∧
      Layout M E U G answer.height ∧ Grows (labels xs) R F U G := by
  obtain ⟨cert,opt⟩ := dynamic_rank_exact (a.restrict c.keeps.1.sub) nd
  obtain ⟨R,F,nm,lo⟩ := cert.layout
  obtain ⟨U,G,w,g⟩ := (c.lift (opt.2 _ (t.restrict c.keeps.1.sub))).run _ _ lo
  exact ⟨c.exact t opt,R,F,U,G,nm,lo,w,g⟩

inductive History : Mat α → S α → (List α → Int) → List α → Int → List Stage → Prop where
  | nil {M : Mat α} {E : S α} {r : List α → Int} (zero : M E = 0) :
      History M E r [] 0 []
  | step {M : Mat α} {E : S α} {r : List α → Int} {bs xs : List α}
      {x : α} {h : Int} {log : List Stage} {k : Nat}
      (m : x ∈ E) (pos : M {x} = 1)
      (prev : History (M ／ {x}) (E \ {x}) (Run.reduced r [x]) bs h log)
      (nd : xs.Nodup) (c : Compression M ∅ (h.toNat+1) E (labels xs) k) :
      History M E r (x :: bs) (dynamicRank r xs).height (⟨h.toNat+1,n (labels xs),k⟩ :: log)

theorem History.release (w : History M E r ys d log) (oracle : SoundRank M E r) :
    Release M E (labels ys) d log := by
  induction w with
  | nil h => rw [labels_nil]; exact .zero h
  | @step M E r bs xs x h log k m p prev nd c ih =>
    have a := (dynamic_rank_exact (oracle.restrict c.keeps.1.sub) nd).2
    rw [labels_cons,un_comm]
    exact .step m p (ih (oracle.next m)) c a

theorem history_exists {E : S α} {ys : List α} {M : Mat α} {r : List α → Int}
    (oracle : SoundRank M E r) (nd : ys.Nodup) (base : Basis M E (labels ys)) :
    ∃ d log, History M E r ys d log := by
  induction ys generalizing M E r with
  | nil =>
    have eq := base.2.2
    rw [labels_nil,M.zero] at eq
    exact ⟨_,_,.nil eq.symm⟩
  | cons x ys ih =>
    obtain ⟨no,u⟩ := List.nodup_cons.mp nd
    have z : x ∉ labels ys := no
    have inc : x ∈ labels (x::ys) := by rw [labels_cons]; exact Or.inr rfl
    have m := base.1 inc
    obtain ⟨pos,rest⟩ := basis_tail base inc
    rw [labels_cons,show (labels ys ∪ {x}) \ {x} = labels ys by sets] at rest
    have a := oracle.next m
    obtain ⟨h,log,w⟩ := ih a u rest
    have tr := release_nonloop m pos (w.release a).correct.1.1
    obtain ⟨X,k,c⟩ := compress_exists
      (tr.mono (show h+1 ≤ ((h.toNat+1 : Nat) : Int) by omega)) (empty_sub E)
    obtain ⟨xs,v,e⟩ := Ground.enumerate X
    rw [← labels_of e] at c
    exact ⟨_,_,.step m pos w v c⟩

theorem checked_release (a : SoundTest M (labels xs) ask) :
    let r := readRank ask
    let bs := readBasis ask xs
    (∃ d log, History M (labels xs) r bs d log) ∧
    ∀ d log, History M (labels xs) r bs d log →
      Exact M (labels xs) d ∧ (log.length : Int) = M (labels xs) ∧
      ∀ w, w ∈ log → (w.cap : Int) ≤ d+1 ∧ w.size ≤ wholeBound w.cap ∧
          w.size + (w.steps : Int) ≤ n (labels xs) := by
  obtain ⟨nd,b⟩ := a.basis (sub_refl _)
  exact ⟨history_exists a.rank nd b,fun _ _ h => (h.release a.rank).correct⟩

end Depth.Oracle.Run
