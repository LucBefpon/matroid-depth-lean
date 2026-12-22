/-
The reserve, paid indices and protected path at one active level.
The sets O and K here are component indices. Later take their unions.
-/
import UnionSide
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {C' : α → S α} {H O S' : S α} {z : Tier α}

theorem Choices.base (a : Choices M E z C' I H j d)
    (b : Offered M E A x z) (e : V = E \ {x}) (s : A ⊆ E) :
    A ⊆ E \ z.side ∧ E \ z.side ⊆ V ∧ ∀ i, i ∈ H → C' i ⊆ V := by
  have h := b.safe
  have y := b.mem
  have t := b.summ.1
  refine ⟨by sets,by sets,?_⟩
  intro i p
  have u := a.high p
  have v := (a.parts.comp _ u.1).1.1
  have dj := a.parts.dis _ u.1 _ a.index u.2
  rw [a.label] at dj
  sets

/-- For an incomplete visible tree the height comes from the local
hierarchy. A complete tree also bounds the heights by restriction. -/
theorem Choices.bound (a : Choices M E z C' I H j d)
    (b : Offered M E A x z) (env : Scene M N E A V x R F G t)
    (time : n R = N V ∨ z.h ≤ t) (hi : i ∈ H) {k : Int}
    (opt : Exact (M ／ (E \ z.side)) (C' i) k) (up : k ≤ z.h) : k ≤ t := by
  rcases time with e|u
  · obtain ⟨s,h,all⟩ := a.base b env.scope (sub_trans env.vis.base env.vis.sub)
    have v : Valid N V R F := ⟨env.old.family,e,env.va⟩
    exact opt.2 _ (a.parts.visible s h env.vis v env.sh (a.high hi).1 (all i hi))
  exact Int.le_trans up u

theorem Choices.trigger (a : Choices M E z C' I H j d)
    (b : Offered M E A x z) (env : Scene M N E A V x R F G t)
    (time : n R = N V ∨ z.h ≤ t) (no : ¬ CommonPlan M E V A R F t) :
    ∃ P w y, Trigger M E V (C' j) R F G t z.h d P w y := by
  have e := env.scope
  have ae := sub_trans env.vis.base env.vis.sub
  have s := (a.base b e ae).1
  obtain ⟨i,p⟩ := nonempty.mp a.some
  obtain ⟨k,opt,l,u⟩ := a.tall i p
  have dt := Int.le_trans l (a.bound b env time p opt u)
  have v := (a.parts.comp _ a.index).1.1
  have sub := sub_trans v (sub_sd _ _)
  have y : x ∈ C' j := a.label.symm ▸ b.mem
  have c : E \ z.side ⊆ E \ C' j := by have := b.sub; sets
  have q := a.heights.1.eqOn (a.parts.private_eq a.index c (sub_refl _)).symm
  exact first_obstruction env (env.vis.bigger (sub_trans s c) (by sets)) sub q dt a.upper (sub_trans s c) no

structure Reserved (M : Mat α) (E V R : S α) (F G : α → S α) (t : Int)
    (z : Tier α) (C' : α → S α) (I H : S α) (j : α)
    (P O K : S α) (i : α) : Prop where
  path : Path R G P
  short : n P ≤ max 0 (t-z.h)
  anchor : i ∈ O
  inside : C' i ⊆ cone V F P
  high : O ∪ K ⊆ H
  dj : Disj O K
  safe : {j} ∪ (O ∪ K) ⊆ quiet M E V R I P F G C'
  full : excess M (E \ z.side) C' ({j} ∪ (O ∪ K)) = excess M (E \ z.side) C' O
  marks : ∃ S', n (S' \ P) + z.score ≤ n K ∧
    ∀ l, l ∈ K → Pays (M ／ (E \ z.side)) (C' l) R F G t S'

theorem Trigger.focus (tr : Trigger M E V (C' j) R F G t h d P w y)
    (q : Path R G Q) (s : Q ⊆ P) (r : j ∈ I) :
    j ∈ quiet M E V R I Q F G C' :=
  ⟨r,fun _ off => tr.safe _ (off.later q s tr.path)⟩

theorem Choices.range (a : Choices M E z C' I H j d)
    (b : Offered M E A x z) (s : J ⊆ I) (p : j ∈ J) :
    z.a ≤ excess M (E \ z.side) C' J ∧ excess M (E \ z.side) C' J ≤ z.b := by
  have l := a.parts.weight.mono _ _ (one_sub p) s
  rw [a.parts.single_excess a.index,a.label,b.level] at l
  have r := a.parts.all_excess s
  rw [show E \ (E \ z.side) = z.side by have := b.sub; sets] at r
  exact ⟨l,Int.le_trans r b.whole⟩


theorem Choices.select (a : Choices M E z C' I H j d)
    (b : Offered M E A x z) (env : Scene M N E A V x R F G t)
    (tr : Trigger M E V (C' j) R F G t z.h d P w y) :
    ∃ Q O K i, Reserved M E V R F G t z C' I H j Q O K i := by
  have ps := a.parts
  have f := ps.weight
  have v := env.vis.sub
  have g := env.old
  have hi := sub_trans a.high (sub_sd _ _)
  have whole := (a.base b env.scope (sub_trans env.vis.base v)).2.2
  obtain ⟨L,T,l,u,p,q,pass⟩ := tr.filter g v ps hi whole
  have many := a.many L T l u p q
  let Z := H \ (L ∪ T)
  let S (Q : S α) := quiet M E V R I Q F G C'
  have good : ∀ Q, Path R G Q → Q ⊆ P → Flat (excess M (E \ z.side) C') I (S Q) :=
    fun _ _ _ => quiet.flat ps v _ _ _ _
  have anti : ∀ Q W, Path R G Q → Path R G W → Q ⊆ W → S W ⊆ S Q :=
    fun _ _ e h t => quiet.anti M E V I F C' e h t
  have low : z.a ≤ z.b := by have := b.cc.1; unfold Tier.c at this; omega
  have range : ∀ i, i ∈ Z →
      z.a ≤ excess M (E \ z.side) C' (S (position F P (C' i))) ∧
      excess M (E \ z.side) C' (S (position F P (C' i))) ≤ z.b := by
    intro i _
    have r := position.path tr.path g (C' i)
    have t := position.sub F P (C' i)
    exact a.range b (good _ r t).1 (tr.focus r t a.index)
  have nn : 0 ≤ z.score+z.c+(z.h-d)+1 := by have := b.pos; have := b.cc; have := a.upper; omega
  obtain ⟨D,i,sub,m,big,same⟩ := one_flat f g tr.path S good anti low range many nn
  let Q := position F P (C' i)
  have r : Path R G Q := position.path tr.path g _
  have t : Q ⊆ P := position.sub _ _ _
  have ih := (sub m).1
  have si := good _ r t
  have use : D ⊆ H ∩ S Q := by
    intro k v'
    have e : k ∈ H := (sub v').1
    have u : k ∈ S (position F P (C' k)) := quiet.contains v g tr.path (whole k e) (hi e)
    exact ⟨e,(same k v').2 ▸ u⟩
  have ss : H ∩ S Q ⊆ I := fun _ t => hi t.1
  obtain ⟨O,K,key,os,ks,dj,small,full⟩ :=
    keep_reserve f ss a.index (pass i (sub m)).2 m use
  have safe : O ∪ K ⊆ H ∩ S Q := un_sub os (sub_trans ks use)
  have savings : n (route R G w \ P) + z.score ≤ n K := by
    have nn := ps.all_excess ss
    rw [show E \ (E \ z.side) = z.side by have := b.sub; sets] at nn
    rw [ps.single_excess (hi ih),a.level _ ih] at small
    have := tr.extra
    have := b.whole
    unfold Tier.c at big
    omega
  refine ⟨Q,O,K,i,r,Int.le_trans (n_mono t) tr.size,key,position.cone (whole i ih) _ _,
    fun _ h => (safe h).1,dj,un_sub (one_sub (tr.focus r t a.index)) (fun _ h => (safe h).2),
    full,Q ∪ (route R G w \ P),?_,?_⟩
  · have := n_mono (show (Q ∪ (route R G w \ P)) \ Q ⊆ route R G w \ P by sets)
    omega
  intro k e
  have de := ks e
  have z' := sub de
  have hk := z'.1
  obtain ⟨n',opt,w',_⟩ := a.tall _ hk
  have dep : ∀ h, HasTree (M ／ (E \ z.side)) (C' k) h → d ≤ h :=
    fun _ c => Int.le_trans w' (opt.2 _ c)
  have pay := (pass k z').1.pay g tr.left.1 (ps.comp k (hi hk)).2 dep
  exact pay.restrictTo P (fun _ v u => (same _ de).1 ⟨v,u⟩)
end Depth.Oracle
