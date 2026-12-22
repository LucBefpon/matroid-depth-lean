/-
Basic algorithm, specified by its exact calls on bounded restrictions.
A run releases a basis in reverse contraction order. It records the
height cap, the size of each final local solve, and the number of
strict reductions. Complexity of realizing the calls is separate.
-/
import Compress
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {H g l a b k : Nat}

structure Stage where
  cap : Nat
  size : Int
  steps : Nat

inductive Release : Mat α → S α → S α → Int → List Stage → Prop where
  | zero {M : Mat α} {E : S α} (r : M E = 0) : Release M E ∅ 0 []
  | step {M : Mat α} {E Z D : S α} {i : α} {d h : Int} {k : Nat} {log : List Stage}
      (m : i ∈ E) (p : M {i} = 1) (prev : Release (M ／ {i}) (E \ {i}) D h log)
      (c : Compression M ∅ (h.toNat+1) E Z k) (sol : Exact M Z d) :
      Release M E ({i} ∪ D) d (⟨h.toNat+1,n Z,k⟩ :: log)

variable {log : List Stage}

theorem Release.correct (r : Release M E D d log) :
    Exact M E d ∧ (log.length : Int) = M E ∧
    ∀ w, w ∈ log → (w.cap : Int) ≤ d+1 ∧
      w.size ≤ wholeBound w.cap ∧ w.size + (w.steps : Int) ≤ n E := by
  induction r with
  | zero r =>
    refine ⟨⟨tree_zero r,fun _ t => t.nonneg⟩,?_,?_⟩ <;> simp [r]
  | @step M E Z D i d h k log q p _ c sol ih =>
    obtain ⟨opt,a,b⟩ := ih
    have nonneg := opt.1.nonneg
    have upper := release_nonloop q p opt.1
    have exactNow := c.exact (upper.mono (by omega)) sol
    have carry := opt.2 _ (exactNow.1.contract (one_sub q))
    refine ⟨exactNow,?_,?_⟩
    · rw [con_r,split_un' (one_sub q),p] at a
      rw [List.length_cons]; omega
    intro w m
    rcases List.mem_cons.mp m with e|t
    · obtain ⟨_,size,num⟩ := c.keeps
      rw [n_zero,Int.add_zero,Int.one_mul] at size
      subst w
      exact ⟨by simp; omega,size,num⟩
    · obtain ⟨a,b,f⟩ := b w t
      have := n_mono (sub_sd E {i})
      exact ⟨by omega,b,by omega⟩

theorem basis_tail (b : Basis M E D) (a : i ∈ D) :
    M {i} = 1 ∧ Basis (M ／ {i}) (E \ {i}) (D \ {i}) := by
  have s := b.1
  have rank := b.2.2
  have ind := b.2.1
  have p := ind.sub (one_sub a)
  unfold Indep at p ind
  rw [n_one] at p
  refine ⟨p,by sets,?_,?_⟩
  · unfold Indep
    rw [con_r,split_un' (one_sub a),p,n_erase a,ind]
  · rw [con_r,con_r,split_un' (one_sub a),split_un' (one_sub (s a)),rank]

theorem release_exists {M : Mat α} {D E : S α} (b : Basis M E D) :
    ∃ d log, Release M E D d log := by
  by_cases e : D = ∅
  · subst D
    have r := b.2.2
    rw [M.zero] at r
    exact ⟨_,_,.zero r.symm⟩
  obtain ⟨j,a⟩ := nonempty.mp e
  obtain ⟨p,u⟩ := basis_tail b a
  obtain ⟨t,log,v⟩ := release_exists u
  have tr := release_nonloop (b.1 a) p v.correct.1.1
  obtain ⟨Z,k,c⟩ := compress_exists
    (tr.mono (show t+1 ≤ ((t.toNat+1 : Nat) : Int) by omega)) (empty_sub E)
  obtain ⟨d,w,_⟩ := (tr.restrict c.keeps.1.sub).minimum
  have r := Release.step (b.1 a) p v c w
  rw [split_un' (one_sub a)] at r
  exact ⟨d,_,r⟩
termination_by (n D).toNat
decreasing_by have := n_erase a; have := n_nonneg (D \ {j}); omega

end Depth.Oracle
