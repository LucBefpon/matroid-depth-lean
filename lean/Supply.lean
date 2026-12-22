/-
Pass from index sets to the actual moving groups. The first restoration
attempt and the auxiliary projections on later levels all use one rule.
-/
import ReserveSet
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {C' : α → S α} {H O S' : S α} {z : Tier α} {r : Int} {l : List (Tier α)}

theorem Reserved.parcel (a : Choices M E z C' I H j d)
    (b : Offered M E A x z) (env : Scene M N E A V x R F G t)
    (time : n R = N V ∨ z.h ≤ t) (z' : Reserved M E V R F G t z C' I H j P O K i) :
    Parcel M E A V R F G t z P (C' i) (joined C' O) (joined C' K) := by
  let Y := ({j} : S α) ∪ (O ∪ K)
  have e : joined C' Y = z.focus ∪ (joined C' O ∪ joined C' K) := by
    unfold Y
    rw [join_merge,join_single,join_merge,a.label]
  have ps := a.parts
  have s := b.sub
  have ee : E \ (E \ z.side) = z.side := by sets
  have uh := sub_trans a.high (sub_sd _ _)
  have zt := sub_trans z'.high uh
  have sy : Y ⊆ I := un_sub (one_sub a.index) zt
  have ot := sub_trans (sub_left O K) zt
  have kt := sub_trans (sub_right O K) zt
  have oj : O ⊆ Y := sub_trans (sub_left _ _) (sub_right _ _)
  have hi := z'.high (Or.inl z'.anchor)
  have whole := ps.new_border sy
  have amount : border M E (joined C' Y) ≤ z.b := by
    rw [whole]
    have u := ps.all_excess sy
    rw [ee] at u
    exact Int.le_trans u b.whole
  have rank : shared M (E \ joined C' Y) (joined C' O) = border M E (joined C' Y) := by
    unfold shared
    rw [ps.new_rank sy (join_sub C' oj),whole]
    exact z'.full.symm
  have target := ps.new_summ sy (show j ∈ Y from Or.inl rfl)
  rw [a.label] at target
  have cut := ps.new_summ sy (oj z'.anchor)
  have side : Summ (M ／ (E \ z.side)) z.side (C' i) := by
    have p := (ps.comp _ (uh hi)).1
    rwa [ee] at p
  have sub : joined C' O ∪ joined C' K ⊆ z.side := by
    have u := ps.scope zt
    rwa [ee,join_merge] at u
  have dis : Disj (joined C' O ∪ joined C' K) z.focus := by
    rw [← join_merge,← a.label]
    have := ps.avoids zt a.index (fun m => (a.high (z'.high m)).2 rfl)
    sets
  have base := a.base b env.scope (sub_trans env.vis.base env.vis.sub)
  have tr : HasTree (M ／ (E \ joined C' Y)) (joined C' Y) (min t z.h) := by
    have dt : d ≤ t := by
      obtain ⟨k,opt,w,up⟩ := a.tall _ hi
      exact Int.le_trans w (a.bound b env time hi opt up)
    have nn := a.heights.1.nonneg
    have up := a.upper
    apply HasTree.eqOn _ (ps.new_rank sy).symm
    apply ps.join_tree sy (by omega)
    rintro k (p|p)
    · rw [mem_one.mp p]
      exact a.heights.1.mono (by omega)
    have kh := z'.high p
    obtain ⟨k',opt,_,le⟩ := a.tall _ kh
    have := a.bound b env time kh opt le
    exact opt.1.mono (by omega)
  rw [e] at amount rank target cut tr
  refine ⟨z'.path,z'.short,in_union C' z'.anchor,z'.inside,a.level _ hi,side,sub,
    ps.dj ot kt z'.dj,dis,amount,rank,target,cut,tr,?_,?_⟩
  · intro l h p q
    rw [← e]
    exact border_union_zero (fun k m => sub_trans (ps.comp k (sy m)).1.1 (sub_sd _ _))
      (fun _ m => (z'.safe m).2 _ ⟨h,p,q⟩)
  obtain ⟨Z,q,p⟩ := z'.marks
  have eq : excess M (E \ z.side) C' (O ∪ K) = excess M (E \ z.side) C' O := by
    have := ps.weight.mono _ _ (sub_left O K) zt
    have top := ps.weight.mono _ _ (sub_right {j} (O ∪ K)) sy
    change excess _ _ _ _ ≤ excess _ _ _ ({j} ∪ (O ∪ K)) at top
    rw [z'.full] at top
    omega
  let pr := prediction (M ／ (E \ z.side)) K C' F G Z P z.score
  refine ⟨pr,prediction.valid env.old p (Int.le_of_lt b.pos) q,
    Int.le_of_eq (prediction.earns _ _ _ _ _ _ _ _).symm,?_⟩
  intro L vis U T v l h u val
  obtain ⟨J,s,w,h',n'⟩ := ps.restore_marks vis env.old env.sh ot kt z'.dj base.1 eq p v l h u val
  exact n'.allocation s w h' _ _

theorem Scene.supply (env : Scene M N E A V x R F G t)
    (time : n R = N V ∨ h ≤ t) (no : ¬ CommonPlan M E V A R F t) :
    Supplied M E A V x R F G t h := by
  intro z b low
  have v : n R = N V ∨ z.h ≤ t := time.imp_right (Int.le_trans low)
  obtain ⟨C',I,H,j,d,a⟩ := b.supply
  obtain ⟨P,w,y,r⟩ := a.trigger b env v no
  obtain ⟨Q,O,K,i,u⟩ := a.select b env r
  exact ⟨Q,C' i,_,_,u.parcel a b env v⟩

/-- Fix the answer before the rank of the visible tree is known. A
single viable rank N witnesses only that the case is nonvacuous. -/
theorem Trip.common (g : Trip M E A x D h r l) (a : 0 ≤ h) (b : 0 ≤ r)
    (many : 4*r+h < points l) (env : Scene M N E A V x R F G t)
    (time : n R = N V ∨ h ≤ t) :
    CommonPlan M E V A R F t := by
  apply Classical.byContradiction
  intro no
  exact no (g.rebuild env a b many (env.supply time no))

theorem Trip.deletion (g : Trip M E A x D h r l) (a : 0 ≤ h) (b : 0 ≤ r)
    (many : 4*r+h < points l) (safe : x ∉ A) (ae : A ⊆ E)
    (H : Int) : Rebuild M E (E \ {x}) A H := by
  refine ⟨by sets,sub_sd _ _,?_⟩
  intro N v t _ tr
  obtain ⟨R,F,va,sh,fit⟩ := tr.trim
  obtain ⟨G,o⟩ := va.lam.forest
  have env : Scene M N E A (E \ {x}) x R F G t := ⟨v,rfl,o,va.share,sh,fit⟩
  obtain ⟨T,D',p⟩ := (g.common a b many env (.inl va.size)).full
  exact ⟨T,D',p N v va⟩

end Depth.Oracle
