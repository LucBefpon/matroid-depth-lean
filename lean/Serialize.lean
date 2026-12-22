/-
Number the rows actually printed by a program. Repeated scopes get
different names. The numbering is arbitrary and lives only in proofs.
-/
import Dynamic
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {rows : List (List α)} {R : S α} {F G : α → S α}

inductive Numbered (F : α → S α) : List (List α) → S α → Prop where
  | nil : Numbered F [] ∅
  | cons {i : α} {R : S α} {xs : List α} {rows : List (List α)}
      (old : Numbered F rows R) (fresh : i ∉ R) (ident : F i = labels xs) :
        Numbered F (xs :: rows) (R ∪ {i})

theorem Numbered.same (u : Numbered F rows R) (e : ∀ i, i ∈ R → G i = F i) :
    Numbered G rows R := by
  induction u with
  | nil => exact .nil
  | cons old fresh ident ih =>
    exact .cons (ih (fun i h => e i (Or.inl h))) fresh ((e _ (Or.inr rfl)).trans ident)

theorem Numbered.find (u : Numbered F rows R) (mem : x ∈ R) :
    ∃ xs, xs ∈ rows ∧ F x = labels xs := by
  induction u with
  | nil => exact False.elim (mem_nil mem)
  | cons old fresh ident ih =>
    rcases mem_un.mp mem with h|h
    · obtain ⟨xs,m,e⟩ := ih h
      exact ⟨xs,List.mem_cons_of_mem _ m,e⟩
    · rw [mem_one.mp h]; exact ⟨_,List.mem_cons_self,ident⟩

variable [Ground α] {M : Mat α} {a : Answer α}

theorem Numbered.count (u : Numbered F rows R) : n R = (rows.length : Int) := by
  induction u with
  | nil => simp
  | @cons i R xs rows old fresh ident ih =>
    rw [(show Disj R {i} by sets).add,n_one,ih,List.length_cons]
    omega

theorem Numbered.paths_eq (u : Numbered F rows R) (Y : S α) :
    n (paths R F Y) = useCount Y rows := by
  induction u with
  | nil =>
    rw [show paths ∅ F Y = ∅ by scopes,n_zero]; rfl
  | @cons i R xs rows old fresh ident ih =>
    rw [useCount]
    split
    · next p =>
      have h : Hit Y (F i) := by rwa [ident]
      have aux : paths (R ∪ {i}) F Y = paths R F Y ∪ {i} := by scopes
      rw [aux,(show Disj (paths R F Y) {i} by scopes).add,n_one,ih,Int.add_comm]
    · next p =>
      have h : ¬Hit Y (F i) := by rwa [ident]
      have aux : paths (R ∪ {i}) F Y = paths R F Y := by scopes
      rw [aux,ih,Int.zero_add]

theorem numbering (small : (rows.length : Int) ≤ n E) :
    ∃ R F, R ⊆ E ∧ Numbered F rows R := by
  induction rows with
  | nil => exact ⟨∅,fun _ => ∅,empty_sub _,.nil⟩
  | cons xs rows ih =>
    rw [List.length_cons] at small
    obtain ⟨R,F,sub,nm⟩ := ih (by omega)
    have card := nm.count
    obtain ⟨i,ie,ir⟩ := not_sub (show ¬E ⊆ R by intro u; have := n_mono u; omega)
    let G := top F (labels xs) i
    have keep : ∀ j, j ∈ R → G j = F j := by
      intro j h
      have ne : j ≠ i := by sets
      simp [G,top,ne]
    exact ⟨_,G,un_sub sub (one_sub ie),.cons (nm.same keep) ir (by simp [G,top])⟩

theorem Realizes.ordered (cert : Realizes M E a) (sub : R ⊆ E) (nm : Numbered F a.rows R) :
    Layout M E R F a.height := by
  have eq := nm.count.trans cert.length
  refine ⟨sub,⟨?_,eq,share_of_cover eq (fun Y s => ?_)⟩,⟨cert.tree.nonneg,?_⟩,?_⟩
  · intro i u j v
    obtain ⟨xs,x,p⟩ := nm.find u
    obtain ⟨ys,y,q⟩ := nm.find v
    rw [p,q]
    exact cert.sets.laminar x y
  · rw [nm.paths_eq]; exact cert.union _ s
  · intro i m
    rw [show above R F {i} = paths R F {i} by scopes,nm.paths_eq]
    exact cert.short _ m
  · intro i u
    obtain ⟨xs,x,p⟩ := nm.find u
    rw [p]
    exact cert.sets.sub x

theorem Realizes.layout (cert : Realizes M E a) :
    ∃ R F, Numbered F a.rows R ∧ Layout M E R F a.height := by
  obtain ⟨R,F,sub,nm⟩ := numbering (Int.le_trans (Int.le_of_eq cert.length) (M.card E))
  exact ⟨R,F,nm,cert.ordered sub nm⟩

/-- At any final compressed call with a known upper bound, the table optimum
is the global optimum and every naming of its actual rows extends. -/
theorem dynamic_lift [DecidableEq α] {ask : List α → Bool} {H k : Nat}
    (red : Compression M A H E (labels xs) k) (high : HasTree M E H)
    (oracle : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    let ans := dynamic ask xs
    Exact M E ans.height ∧
    ∀ R F, R ⊆ labels xs → Numbered F ans.rows R →
      ∃ U G, Layout M E U G ans.height ∧ Grows (labels xs) R F U G := by
  obtain ⟨cert,opt⟩ := dynamic_exact oracle nd
  refine ⟨red.exact high opt,?_⟩
  intro R F s nm
  exact (red.lift (opt.2 _ (high.restrict red.keeps.1.sub))).run R F (cert.ordered s nm)

end Depth.Oracle.Run
