/-
Turn the finite pair check and the private-depth comparisons into the
hypothesis of the restoration theorem, in both directions.
-/
import FlatCheck
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable [DecidableEq α]
variable {bs ds is js ps qs rs : List α}
variable {I J L P Q R T : S α}
variable {F G : α → S α} {i y z : α}

variable {w : List α → Int} {f : S α → Int} {d : α → Int}

def permit (w : List α → Int) (d : α → Int) (is : List α) (i : α) (H : Nat) : Bool :=
  (subsets is).any fun js =>
    !js.isEmpty && !(js.contains i) &&
    (js.all fun z => decide (d i ≤ d z)) && pairsCheck w is js i H

variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}


def Enough (f : S α → Int) (d : α → Int) (I : S α) (i : α) (H : Nat) :=
  ∃ J, J ⊆ I ∧ J ≠ ∅ ∧ i ∉ J ∧ (∀ j, j ∈ J → d i ≤ d j) ∧
    ∀ P Q, Flat f I P → Flat f I Q → i ∉ P ∪ Q → ((H+1 : Nat) : Int) ≤ n (J \ (P ∪ Q))

theorem permit_iff (ok : Reads f (labels is) w) (nd : is.Nodup) :
    permit w d is i H = true ↔ Enough f d (labels is) i H := by
  simp only [permit,List.any_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨js,m,⟨⟨a,b⟩,c⟩,e⟩
    obtain ⟨p,s⟩ := listed nd m
    exact ⟨labels js,s,by simpa [labels_empty] using a,by simpa using b,c,
      (pair_test ok nd p).mp e⟩
  · rintro ⟨J,s,n,x,u,v⟩
    obtain ⟨js,m,e⟩ := subsets_all s
    subst J
    refine ⟨js,m,⟨⟨?_,?_⟩,u⟩,(pair_test ok nd (listed nd m).1).mpr v⟩
    · simpa [labels_empty] using n
    · simpa using x

omit [DecidableEq α] in
theorem enough_ready (m : i ∈ I) (ht : ∀ j, j ∈ I → Exact (M ／ B) (F j) (d j)) :
    Enough (excess M B F) d I i H ↔ Ready M B I F (I \ {i}) (H+1) i := by
  constructor
  · rintro ⟨J,s,n,x,u,v⟩
    refine ⟨J ∪ {i},J,d i,un_sub s (one_sub m),sub_left _ _,by sets,n,⟨Or.inr rfl,x⟩,
      ?_,(ht i m).1,fun j p z tree => Int.le_trans (u j p) ((ht j (s p)).2 z tree)⟩
    intro j h
    have id : j = i := by sets
    rw [id]
    exact v
  · rintro ⟨X,J,l,b,s,k,n,u,rep,tr,z⟩
    have y : i ∈ X \ J := u
    have bnd := (ht i m).2 _ tr
    refine ⟨J,sub_trans s b,n,y.2,?_,rep i y⟩
    intro j p
    exact Int.le_trans bnd (z j p _ (ht j (b (s p))).1)

def widthAt (r : List α → Int) (bs : List α) (blocks : α → List α) (ps : List α) : Int :=
  let joined := ps.flatMap blocks
  r joined - reduced r bs joined

def depthAt (r : List α → Int) (bs : List α) (blocks : α → List α) (i : α) : Int :=
  (dynamicRank (reduced r bs) (blocks i)).height

variable {blocks : α → List α}

omit [DecidableEq α] in
theorem width_reads (q : SoundRank M E r)
    (p : Parts M E (labels bs) I (fun i => labels (blocks i))) :
    Reads (excess M (labels bs) (fun i => labels (blocks i))) I (widthAt r bs blocks) := by
  intro ps s
  have z := p.scope s
  rw [← labels_group] at z
  have a := q.reduced (xs := bs) (Y := E \ labels bs) (un_sub p.base (sub_sd _ _))
  simp only [widthAt,excess]
  rw [q _ (sub_trans z (sub_sd _ _)),a _ z,labels_group]

theorem depth_exact (q : SoundRank M E r)
    (p : Parts M E (labels bs) I (fun i => labels (blocks i)))
    (nd : ∀ j, j ∈ I → (blocks j).Nodup)
    (i : α) (m : i ∈ I) :
    Exact (M ／ labels bs) (labels (blocks i)) (depthAt r bs blocks i) := by
  have s := (p.comp i m).1.1
  have a := q.reduced (xs := bs) (Y := E \ labels bs) (un_sub p.base (sub_sd _ _))
  exact (dynamic_rank_exact (a.restrict s) (nd i m)).2

theorem deletion_test (q : SoundRank M E r)
    (p : Parts M E (labels bs) (labels is) (fun i => labels (blocks i)))
    (nd : ∀ j, j ∈ labels is → (blocks j).Nodup) (nr : is.Nodup) (m : i ∈ labels is) :
    permit (widthAt r bs blocks) (depthAt r bs blocks) is i H = true ↔
    Ready M (labels bs) (labels is) (fun i => labels (blocks i)) (labels is \ {i}) (H+1) i :=
  (permit_iff (width_reads q p) nr).trans (enough_ready m (depth_exact q p nd))

end Depth.Oracle.Run
