/-
The calculated attachment test uses actual exterior ranks. Every old
answer within the threshold extends using the computed private optimum.
-/
import ListLift
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

variable {R P I : S α} {F G : α → S α}
variable [Ground α] {M N : Mat α} {ask : List α → Bool} {r : List α → Int}
variable {h t : Int} {H j k : Nat}


theorem row_graft (dj : Disj D C) (old : Layout M D R F t)
    (new : Layout (M ／ D) C U G h)
    (chain : ∀ i, i ∈ Need M D C R F → ∀ j, j ∈ Need M D C R F →
      F i ⊆ F j ∨ F j ⊆ F i)
    (space : n (Need M D C R F) + h ≤ t) :
    Layout M (D ∪ C) (R ∪ U) (graft R (Need M D C R F) C F G) t := by
  obtain ⟨s,va,sh,fa⟩ := old
  obtain ⟨f,pr,ps,ga⟩ := new
  let P := Need M D C R F
  have rows := dj.shrink s f
  have up : ∀ i, i ∈ P → ∀ j, j ∈ R → F i ⊆ F j → j ∈ P :=
    fun _ a _ b c => need_up a b c
  have lam := graft_lam dj rows fa ga va.lam pr.lam up chain
  refine ⟨by sets,⟨lam,?_,share_of_tests lam ?_⟩,
    graft_short dj rows fa ga sh ps space,?_⟩
  · rw [rows.add,va.size,pr.size,con_r]; omega
  · intro i hi
    rcases mem_un.mp hi with a|a
    · exact graft_old dj rows va fa pr i a (sub_refl _)
    · exact graft_private dj rows va ga pr i a P
  · intro i m
    rcases mem_un.mp m with p|p
    · rw [graft_left p]
      have := fa i p
      growth
    · rw [graft_right (fun a => rows a p)]
      exact sub_trans (ga i p) (sub_right _ _)

theorem Allowed.recover (a : Allowed M (D ∪ C) A H C) (dj : Disj D C)
    (old : Layout M D R F t) (lo : t ≤ H) (new : Layout (M ／ D) C U G h)
    (opt : Exact (M ／ D) C h) :
    Layout M (D ∪ C) (R ∪ U) (graft R (Need M D C R F) C F G) t := by
  obtain ⟨B,I,V,i,fam,_,m,can,rfl⟩ := a.data
  obtain ⟨X,J,l,b,c,y,n,u,r,tree,bound⟩ := can
  have e := (fam.comp i m).1.1
  have base : B ⊆ D := by have := fam.base; sets
  have sub : D ⊆ (D ∪ V i) \ V i := by sets
  have inc : ∀ j, j ∈ J → V j ⊆ D := by
    intro j z
    have f := (fam.comp j (b (c z))).1.1
    have d := fam.dis j (b (c z)) i m (y z).2
    sets
  have proxy := fam.survivors (sub_trans c b) base (sub_left _ _) inc
  have tr : HasTree M D t := ⟨R,F,old.valid,old.short⟩
  obtain ⟨j,z⟩ := Depth.nonempty.mp n
  have s := (fam.comp j (b (c z))).1.1
  have fit := bound j z _ ((tr.contract base).restrict (show V j ⊆ D \ B by
    have := inc j z; sets))
  have le := opt.2 _ (tree.eqOn (fam.private_eq m base sub).symm)
  have rounds : t < ((H+1 : Nat) : Int) := by omega
  have chain := fam.required_chain b c r rounds u base sub inc proxy old.valid old.short
  have room := fam.required_room b c r rounds u base sub inc bound proxy old.valid old.short
  have height := need_length (fun _ => fit) chain (fun _ a => a.1) room
  exact row_graft dj old new chain (by omega)

variable [DecidableEq α] {l b : Answer α}

theorem rebuilt_correct (q : SoundRank M (labels xs ∪ labels ys) r)
    (a : Allowed M (labels xs ∪ labels ys) A H (labels ys))
    (dj : Disj (labels xs) (labels ys)) (old : Right M (labels xs) l)
    (lo : l.height ≤ H) (new : Right (M ／ labels xs) (labels ys) b) :
    Right M (labels xs ∪ labels ys) (rebuilt r xs ys l b) := by
  obtain ⟨R,F,nm,w⟩ := old.1.layout
  obtain ⟨U,G,nu,v⟩ := new.1.layout
  have names := rebuilt_numbered q nm nu (dj.shrink w.ids v.ids)
  have lay := a.recover dj w lo v new.2
  refine ⟨answer_of_layout names lay,⟨_,_,lay.valid,lay.short⟩,?_⟩
  exact fun t tr => old.2.2 t (tr.restrict (sub_left _ _))

def bring (r : List α → Int) (xs ys : List α) (old : Answer α) :=
  rebuilt r xs ys old (dynamicRank (reduced r xs) ys)

theorem bring_correct (q : SoundRank M (labels xs) r)
    (a : Allowed M (labels xs) A H (labels ys)) (nd : ys.Nodup)
    (old : Right M (labels (minus xs ys)) l) (lo : l.height ≤ H) :
    Right M (labels xs) (bring r (minus xs ys) ys l) := by
  have dis : Disj (labels (minus xs ys)) (labels ys) := by rw [labels_minus]; exact sd_disj _ _
  have eq : labels (minus xs ys) ∪ labels ys = labels xs := by rw [labels_minus,split_un a.sub]
  have pr := dynamic_rank_exact (q.reduced (show labels (minus xs ys) ∪ labels ys ⊆ labels xs by rw [eq]; exact sub_refl _)) nd
  have ok := rebuilt_correct (show SoundRank M (labels (minus xs ys) ∪ labels ys) r by rwa [eq])
    (show Allowed M (labels (minus xs ys) ∪ labels ys) A H (labels ys) by rwa [eq]) dis old lo pr
  rwa [eq] at ok

end Depth.Oracle.Run
