/-
Moving between the serialized answer and a row-indexed layout in both
directions. Keep every surviving row, including repeated scopes.
-/
import ExecuteStep
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {rows fresh : List (List α)} {R P : S α} {F G : α → S α}

theorem Numbered.row (nm : Numbered F rows R) (mem : xs ∈ rows) :
    ∃ i, i ∈ R ∧ F i = labels xs := by
  induction nm with
  | nil => simp at mem
  | @cons i R ys ys' old new id ih =>
    rcases List.mem_cons.mp mem with e|m
    · exact ⟨i,Or.inr rfl,by rw [e,id]⟩
    obtain ⟨j,k,h⟩ := ih m
    exact ⟨j,Or.inl k,h⟩

theorem Numbered.append (nm : Numbered F rows R) (other : Numbered F fresh U)
    (d : Disj R U) : Numbered F (rows ++ fresh) (R ∪ U) := by
  induction nm with
  | nil => rw [empty_un,List.nil_append]; exact other
  | @cons i R xs xs' old new eq ih =>
    have sub := d.shrink (sub_left _ _) (sub_refl _)
    rw [show R ∪ {i} ∪ U = R ∪ U ∪ {i} by sets,List.cons_append]
    exact .cons (ih sub) (by sets) eq

theorem Numbered.map (nm : Numbered F rows R) (act : List α → List α)
    (f : ∀ i, i ∈ R → ∀ xs, F i = labels xs → G i = labels (act xs)) :
    Numbered G (rows.map act) R := by
  induction nm with
  | nil => exact .nil
  | cons old new eq ih =>
    exact .cons (ih (fun i m => f i (Or.inl m))) new (f _ (Or.inr rfl) _ eq)

variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}

variable {ans : Answer α}

theorem answer_of_layout (nm : Numbered F ans.rows R) (w : Layout M E R F ans.height) :
    Realizes M E ans := by
  refine ⟨⟨R,F,w.valid,w.short⟩,⟨?_,?_⟩,nm.count.symm.trans w.valid.size,?_,?_⟩
  · intro xs p
    obtain ⟨i,m,e⟩ := nm.row p
    rw [← e]
    exact w.fit i m
  · intro xs p ys q
    obtain ⟨i,m,e⟩ := nm.row p
    obtain ⟨j,u,f⟩ := nm.row q
    rw [← e,← f]
    exact w.valid.lam m u
  · intro Y s
    rw [← nm.paths_eq]
    exact w.valid.cover s
  · intro x m
    rw [← nm.paths_eq,show paths R F {x} = above R F {x} by scopes]
    exact w.short.2 m

variable [DecidableEq α]

def extendRow (r : List α → Int) (xs ys row : List α) :=
  if reduced r xs ys < reduced r (minus xs row) ys then row ++ ys else row

def rebuilt (r : List α → Int) (xs ys : List α) (l b : Answer α) : Answer α :=
  ⟨l.height, (l.rows.map (extendRow r xs ys)) ++ b.rows⟩

theorem extend_eq (q : SoundRank M (labels xs ∪ labels ys) r)
    (nm : Numbered F rows R) (G : α → S α) :
    Numbered (graft R (Need M (labels xs) (labels ys) R F) (labels ys) F G)
      (rows.map (extendRow r xs ys)) R := by
  apply nm.map
  intro i u zs eq
  have a := q.reduced (xs := xs) (Y := labels ys) (sub_refl _)
  have b := q.reduced (xs := minus xs zs) (Y := labels ys)
    (by rw [labels_minus]; sets)
  rw [graft_left u,extendRow,a _ (sub_refl _),b _ (sub_refl _),labels_minus,← eq]
  split
  · next hit =>
    have p : i ∈ Need M (labels xs) (labels ys) R F := ⟨u,hit⟩
    rw [labels_append,← eq]
    exact s_ext.mpr (fun _ => by simp only [mem_grow,mem_un,p,true_and])
  · next miss =>
    have no : i ∉ Need M (labels xs) (labels ys) R F := fun v => miss v.2
    rw [← eq]
    exact s_ext.mpr (fun _ => by simp only [mem_grow,no,false_and,or_false])

theorem rebuilt_numbered (q : SoundRank M (labels xs ∪ labels ys) r)
    (a : Numbered F rows R) (b : Numbered G fresh U) (dis : Disj R U) :
    Numbered (graft R (Need M (labels xs) (labels ys) R F) (labels ys) F G)
      (rows.map (extendRow r xs ys) ++ fresh) (R ∪ U) :=
  (extend_eq q a G).append (b.same (fun _ m => graft_right (fun u => dis u m) _ _ _ _)) dis

end Depth.Oracle.Run
