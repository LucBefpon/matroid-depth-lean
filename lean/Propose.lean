/-
Enumerating an exterior and representatives on a bounded ground set.
The output of a successful proposal is one whole component to omit.
-/
import Permit
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {β γ : Type} {ls : List β} {inspect : β → Option γ} {u : β} {v : γ}

def firstAnswer (l : List β) (inspect : β → Option γ) := l.findSome? inspect

theorem first_yes (h : firstAnswer ls inspect = some v) :
    ∃ x, x ∈ ls ∧ inspect x = some v := by
  induction ls with
  | nil => simp [firstAnswer] at h
  | cons i is ih =>
    cases e : inspect i with
    | none =>
      rw [firstAnswer,List.findSome?,e] at h
      obtain ⟨x,m,q⟩ := ih h
      exact ⟨x,List.mem_cons_of_mem _ m,q⟩
    | some z =>
      rw [firstAnswer,List.findSome?,e] at h
      exact ⟨i,List.mem_cons_self,e.trans h⟩

theorem first_exists (m : u ∈ ls) (h : inspect u = some v) :
    ∃ x, firstAnswer ls inspect = some x := by
  induction ls with
  | nil => simp at m
  | cons i is ih =>
    rw [firstAnswer,List.findSome?]
    cases e : inspect i with
    | none =>
      cases List.mem_cons.mp m with
      | inl q => rw [← q,h] at e; contradiction
      | inr q => exact ih q
    | some z => exact ⟨z,rfl⟩

variable [DecidableEq α]
variable {bs ds is js ps qs rs : List α}
variable {I J L P Q R T : S α}
variable {F G : α → S α} {i y z : α}

variable {blocks : α → List α}

def different (blocks : α → List α) (is : List α) :=
  is.all fun i => is.all fun j => i == j || separate (blocks i) (blocks j)

def propose (r : List α → Int) (H : Nat) (bs : List α)
    (blocks : α → List α) (is : List α) : Option (List α) :=
  if different blocks is then
    (pick is (fun i => permit (widthAt r bs blocks) (depthAt r bs blocks) is i H)).map blocks
  else none

def privateAt (r : List α → Int) (xs bs : List α) :=
  pieces (reduced r bs) (minus xs bs)

def tryBase (r : List α → Int) (H : Nat) (xs us bs : List α) : Option (List α) :=
  if incl us bs then
    firstAnswer (subsets (minus xs bs)) (propose r H bs (privateAt r xs bs))
  else none

def omitOne (r : List α → Int) (H : Nat) (xs us : List α) : Option (List α) :=
  firstAnswer (subsets xs) (tryBase r H xs us)

theorem different_iff : different blocks is = true ↔
    ∀ i, i ∈ labels is → ∀ j, j ∈ labels is → i ≠ j → Disj (labels (blocks i)) (labels (blocks j)) := by
  simp only [different,List.all_eq_true,Bool.or_eq_true,beq_iff_eq,separate_iff,mem_labels]
  grind only

variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}


structure Allowed (M : Mat α) (E A : S α) (H : Nat) (Y : S α) : Prop where
  data : ∃ B I F i, Parts M E B I F ∧ A ⊆ B ∧ i ∈ I ∧
    Ready M B I F (I \ {i}) (H+1) i ∧ Y = F i

theorem private_eq (q : SoundRank M (labels xs) r) (nd : xs.Nodup) (s : labels bs ⊆ labels xs)
    (m : i ∈ labels xs \ labels bs) :
    Comp (M ／ labels bs) (labels xs \ labels bs) (labels (privateAt r xs bs i)) := by
  have h := pieces_comp (q.after_contract s) (minus_nd bs nd) (i := i) (by rwa [labels_minus])
  rwa [labels_minus] at h

omit [Ground α] in
theorem private_nd (r : List α → Int) (nd : xs.Nodup) (m : i ∈ labels xs \ labels bs) :
    (privateAt r xs bs i).Nodup :=
  pieces_nd _ (minus_nd bs nd) (by rwa [labels_minus])

omit [Ground α] in
theorem private_mem (r : List α → Int) (m : i ∈ labels xs \ labels bs) :
    i ∈ labels (privateAt r xs bs i) :=
  block_contains (xs := minus xs bs) (by rwa [labels_minus])

theorem omit_safe (q : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (z : omitOne r H xs us = some ys) :
    ys.Nodup ∧ Allowed M (labels xs) (labels us) H (labels ys) := by
  obtain ⟨bs,m,u⟩ := first_yes z
  have b := (listed nd m).2
  unfold tryBase at u
  split at u
  · next test =>
    obtain ⟨is,member,tr⟩ := first_yes u
    obtain ⟨unique,s⟩ := listed (minus_nd bs nd) member
    rw [labels_minus] at s
    unfold propose at tr
    split at tr
    · next valid =>
      obtain ⟨i,a,g⟩ := Option.map_eq_some_iff.mp tr
      obtain ⟨ini,p⟩ := pick_some a
      have part : Parts M (labels xs) (labels bs) (labels is)
          (fun j => labels (privateAt r xs bs j)) :=
        ⟨b,fun _ h => private_eq q nd b (s h),different_iff.mp valid⟩
      have all := fun j (h : j ∈ labels is) => private_nd r nd (s h)
      have can := (deletion_test q part all unique (show i ∈ labels is from ini)).mp p
      rw [← g]
      exact ⟨all i ini,⟨_,_,_,i,part,incl_iff.mp test,ini,can,rfl⟩⟩
    · contradiction
  · contradiction

end Depth.Oracle.Run
