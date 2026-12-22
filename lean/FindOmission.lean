/-
Get distinct names from the components themselves. The weighted
selection theorem guarantees a deletion in every oversized yes-instance.
-/
import Propose
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {F G : α → S α} {I J : S α} {b g : Nat}
variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}


theorem representatives (s : B ⊆ E)
    (c : ∀ i, i ∈ E \ B → Comp (M ／ B) (E \ B) (F i))
    (mem : ∀ i, i ∈ E \ B → i ∈ F i) :
    ∃ I, I ⊆ E \ B ∧ Parts M E B I F ∧ joined F I = E \ B := by
  let P := fun I => I ⊆ E \ B ∧ Parts M E B I F
  have init : P ∅ := ⟨empty_sub _,s,fun _ h => False.elim h,fun _ h => False.elim h⟩
  obtain ⟨I,⟨a,u⟩,maxi⟩ := large_set P ∅ init
  refine ⟨I,a,u,sub_anti (u.scope (sub_refl _)) ?_⟩
  intro i m
  apply Classical.byContradiction
  intro bad
  have n : i ∉ I := fun h => bad ⟨i,h,mem _ m⟩
  have w := c i m
  have fresh : ∀ j, j ∈ I → Disj (F i) (F j) :=
    fun j p => w.disj (u.comp j p) (fun e => bad ⟨j,p,e ▸ mem i m⟩)
  have extra : I ∪ {i} ⊆ E \ B := un_sub a (one_sub m)
  have ok : P (I ∪ {i}) := by
    refine ⟨extra,s,fun x p => c x (extra p),?_⟩
    intro x xm y ym ne
    rcases mem_un.mp xm with l|l <;> rcases mem_un.mp ym with r|r
    · exact u.dis x l y r ne
    · rw [mem_one.mp r]; exact (fresh x l).sym
    · rw [mem_one.mp l]; exact fresh y r
    · exact False.elim (ne ((mem_one.mp l).trans (mem_one.mp r).symm))
  have eq := eq_of_card (sub_left I {i}) (maxi _ ok)
  exact n (eq.symm ▸ (show i ∈ I ∪ {i} from Or.inr rfl))

theorem rename_family (p : SmallFamily M E A H B I F g b) (q : Parts M E B J G)
    (cover : joined G J = E \ B) :
    SmallFamily M E A H B J G g b := by
  refine ⟨q,p.base,cover,p.pay,?_,?_,?_⟩
  · have v := p.width
    unfold excess at v ⊢
    rwa [p.cover,← cover] at v
  · intro i m k w
    have c := q.comp i m
    obtain ⟨x,y⟩ := nonempty.mp c.2.1
    have u := c.1.1 y
    rw [← p.cover] at u
    obtain ⟨z,a,t⟩ := mem_join.mp u
    have e := c.eq_of_hit (p.parts.comp z a) ⟨x,y,t⟩
    rw [e]
    apply p.light z a k
    unfold excess at w ⊢
    rw [join_single,e] at w
    rwa [join_single]
  · have v := p.large
    rwa [p.cover,← cover] at v

theorem distinct_omit (tr : HasTree M E H)
    (p : SmallFamily M E A H B I F g b) :
    ∃ i, i ∈ I ∧ Ready M B I F (I \ {i}) (H+1) i := by
  have nn : 0 ≤ rate H^g := Int.pow_nonneg (by have := rate_min H; omega)
  obtain ⟨L,s,k,r⟩ := p.parts.weighted_select tr b nn p.light p.width
  have w := p.large
  obtain ⟨i,m,z⟩ := not_sub (show ¬I ⊆ L by
    intro sub
    have g := n_mono (join_sub F sub)
    unfold loadBound at w
    omega)
  exact ⟨i,m,(r i ⟨m,z⟩).mono (by sets)⟩

variable [DecidableEq α] {bs is : List α}

theorem omit_exists (q : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (tr : HasTree M (labels xs) H) (base : labels us ⊆ labels xs)
    (big : (1 + n (labels us)) * wholeBound H < n (labels xs)) :
    ∃ ys, omitOne r H xs us = some ys := by
  obtain ⟨B,I,F,g,b,p⟩ := locate_small tr base big
  obtain ⟨bs,t,be⟩ := subsets_all p.parts.base
  subst B
  let blocks := privateAt r xs bs
  have bb := p.parts.base
  obtain ⟨J,a,u,all⟩ := representatives bb
    (F := fun i => labels (blocks i)) (fun i m => private_eq q nd bb m) (fun i m => private_mem r m)
  obtain ⟨is,v,e⟩ := subsets_all (show J ⊆ labels (minus xs bs) by rwa [labels_minus])
  subst J
  obtain ⟨i,m,w⟩ := distinct_omit tr (rename_family p u all)
  have nr := (listed (minus_nd bs nd) v).1
  have un := fun j (h : j ∈ labels is) => private_nd r nd (a h)
  have test := (deletion_test q u un nr m).mpr w
  obtain ⟨y,pickEq⟩ := pick_exists (ls := is) (v := i)
    (p := fun z => permit (widthAt r bs blocks) (depthAt r bs blocks) is z H) m test
  have chosen : propose r H bs blocks is = some (blocks y) := by
    rw [propose,ite_eq_left (different_iff.mpr u.dis),pickEq]; rfl
  obtain ⟨ans,ok⟩ := first_exists (inspect := propose r H bs blocks) v chosen
  apply first_exists t (v := ans)
  rw [tryBase,ite_eq_left (incl_iff.mpr p.base)]
  exact ok

end Depth.Oracle.Run
