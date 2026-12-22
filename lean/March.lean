/-
Walk through the active levels, adding explicit charges in sequence.
The set (U ∖ B) ∖ D is untouched by later moves inside D.
-/
import Parcel
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {z : Tier α} {h₀ r₀ r : Int} {l : List (Tier α)}
variable {O Q' : S α} {plan : Forecast α}

structure Begin (M N : Mat α) (E A V : S α) (x : α) (R : S α) (F G : α → S α)
    (t : Int) (B P : S α) (h₀ r₀ : Int) : Prop where
  env : Scene M N E A V x R F G t
  vis : Visible M N E V B
  keeps : A ⊆ B
  path : Path R G P
  time : n P + min t h₀ ≤ t
  fee : border M E (E \ B) ≤ r₀-h₀
  tree : HasTree (M ／ B) (E \ B) (min t h₀)
  safe : ∀ i, i ∈ R → i ∉ P → ¬P ⊆ route R G i →
      border (M ／ (V \ F i)) E (E \ B) = 0

structure March (M N : Mat α) (E A V R : S α) (F G : α → S α) (t : Int)
    (B P : S α) (h₀ r₀ : Int)
    (D U : S α) (plan : Forecast α) (Q : S α) (h r : Int) (l : List (Tier α)) : Prop where
  pool : Pool M N E A V B U R F G plan
  sub : P ⊆ Q
  path : Path R G Q
  rem : D ⊆ E \ B
  avail : D ∩ V ⊆ U
  bound : border (M ／ B) (E \ B) D ≤ h₀-h
  full : shared M B ((U \ B) \ D) = border M E (E \ B)
  late : n Q ≤ t - min t h₀ + (h₀-h)
  held : border M E (E \ B) - shared M B (((U \ B) \ D) ∩ cone V F Q) ≤ r₀-r
  walk : ∀ i, i ∈ Q → i ∉ P → border M E (E \ B) -
      shared M B (((U \ B) \ D) ∩ F i) + max 0 (n (Q \ G i) - (t-min t h₀))
      ≤ plan.saved (Q \ G i)
  budget : 2*r₀+h₀ ≤ plan.saved Q + credit l

theorem March.finish (m : March M N E A V R F G t B P h₀ r₀ D U plan Q h r l)
    (b : Begin M N E A V x R F G t B P h₀ r₀)
    (enough : toll M B U (cone V F Q) + max 0 (n Q-(t-min t h₀)) ≤ plan.saved Q) :
    CommonPlan M E V A R F t := by
  apply m.pool.rebuild b.env.sh b.env.fit b.path m.path m.sub b.tree b.time b.safe _ enough
  intro i q p
  have := shared_mono M B (show ((U \ B) \ D) ∩ F i ⊆ (U \ B) ∩ F i by sets)
  have := m.walk i q p
  rw [m.pool.retained]
  omega

theorem March.end_walk (m : March M N E A V R F G t B P h₀ r₀ D U plan Q h r [])
    (b : Begin M N E A V x R F G t B P h₀ r₀)
    (u : 0 ≤ h) :
    CommonPlan M E V A R F t := by
  have := m.budget
  rw [credit] at this
  have := b.fee
  have := border_nn M (sub_sd E B)
  have := m.late
  have := border_nn (M ／ B) m.rem
  have := m.bound
  apply m.finish b
  unfold toll
  rw [m.pool.retained]
  omega

theorem March.ready (m : March M N E A V R F G t B P h₀ r₀ D U plan Q h r (z::l)) :
    2*(r₀-z.next)+(h₀-z.h) ≤ plan.saved Q ∧
      2*r₀+h₀ ≤ plan.saved Q+z.score+credit l := by
  have := m.budget
  rw [credit,Tier.left] at this
  omega

theorem March.fork (m : March M N E A V R F G t B P h₀ r₀ D U plan Q h r (z::l))
    (b : Begin M N E A V x R F G t B P h₀ r₀)
    (p : Parcel M E A V R F G t z T X O I)
    (v : Offered M E A x z) (s : z.side ⊆ D)
    (time : z.h ≤ h) (fee : z.r ≤ r)
    (price : z.a-(h₀-z.h) ≤ shared M B X)
    (le : ¬Q ⊆ T) (ge : ¬T ⊆ Q) :
    CommonPlan M E V A R F t := by
  have dj : Disj (cone V F Q) (cone V F T) := Path.fork b.env.old m.path p.path le ge
  have ux : X ⊆ U \ B := by
    have := sub_trans (sub_trans p.piece.1 s) m.rem
    have := sub_trans p.piece.1 s
    have : X ⊆ V := fun _ q => (p.inside q).1
    have := m.avail
    sets
  have right := shared_mono M B (show X ⊆ (U \ B) \ cone V F Q by have := p.inside; sets)
  have left := shared_mono M B
    (show ((U \ B) \ D) ∩ cone V F Q ⊆ (U \ B) ∩ cone V F Q by sets)
  have := m.ready.1
  have := m.held
  have := m.late
  have := v.cc.2.1
  have := b.fee
  have := m.bound
  have := border_nn (M ／ B) m.rem
  apply m.finish b
  unfold toll
  rw [m.pool.retained]
  simp only [Tier.next] at *
  omega


theorem shared_cap (M : Mat α) (b : B ⊆ E) (v : T ⊆ E \ B) :
    shared M B T ≤ border M E (E \ B) := by
  have := shared_mono M B v
  rw [border_swap _ b]
  unfold shared at this ⊢
  unfold border loss
  rw [con_r M B (E \ B),split_un' b] at this
  omega

omit [Ground α] in
theorem Path.strict_eq (p : Path R G P) (q : Path R G Q) (s : P ⊆ Q)
    (i : α) (e : i ∈ P) : Q \ G i = P \ G i := by
  refine sub_anti ?_ (by sets)
  intro j z
  exact ⟨p.2.1 _ e _ (q.1 z.1) ((q.2.2 i (s e) j z.1).resolve_right z.2),z.2⟩

theorem March.advance (m : March M N E A V R F G t B P h₀ r₀ D U plan Q h r (z::l))
    (b : Begin M N E A V x R F G t B P h₀ r₀)
    (p : Parcel M E A V R F G t z T X O I)
    (v : Offered M E A x z) (s : z.side ⊆ D)
    (time : z.h ≤ h) (fee : z.r ≤ r)
    (bd : border (M ／ B) (E \ B) z.focus ≤ h₀-z.h)
    (price : z.a-(h₀-z.h) ≤ shared M B X)
    (le : Q ⊆ Q') (ge : T ⊆ Q') (alt : Q' = Q ∨ Q' = T) :
    ∃ J', March M N E A V R F G t B P h₀ r₀ z.focus (U \ I) J' Q' z.h z.next l := by
  have be := sub_trans b.vis.base b.vis.sub
  have pv : O ∪ I ⊆ V := p.visible v b.env.scope
  have sub := sub_trans p.scope s
  have av := m.avail
  have into : O ∪ I ⊆ U := fun _ a => av ⟨sub a,pv a⟩
  have rem := m.rem
  have au := sub_trans b.keeps m.pool.lo
  obtain ⟨extra,est,w,g⟩ := p.marks
  have pass (L : Mat α) (w : Visible M L E V A) (v : Share L V R F) :
      Allocation L V (U \ I) R R F G (plan.add extra) :=
    (m.pool.allocation L w v).next (fun T => g L w U T m.pool.hi au into)
  have hi := sub_trans (sub_sd U I) m.pool.hi
  have lo : B ⊆ U \ I := by have := m.pool.lo; sets
  have e := v.summ.1
  have u : ((U \ B) \ D) ⊆ (((U \ I) \ B) \ z.focus) := by sets
  have old := shared_mono M B u
  have inc := shared_cap M be
    (show (((U \ I) \ B) \ z.focus) ⊆ E \ B by have := b.vis.sub; sets)
  have full := Int.le_antisymm inc (Int.le_trans (Int.le_of_eq m.full.symm) old)
  have access : X ⊆ (((U \ I) \ B) \ z.focus) := by
    have := p.skips
    have := p.dj
    have := p.anchor
    sets
  have cost : border M E (E \ B) - shared M B X ≤ r₀-z.next := by
    have := b.fee
    unfold Tier.next
    omega
  have path : Path R G Q' := alt.elim (fun a => a.symm ▸ m.path) (fun a => a.symm ▸ p.path)
  have more := m.ready
  have ge₀ := v.cc.2.1
  have t₀ := m.bound
  have t₁ := border_nn (M ／ B) rem
  have length : n Q' ≤ t - min t h₀ + (h₀-z.h) := by
    have := p.short
    have := m.late
    rcases alt with a|a <;> rw [a] <;> omega
  refine ⟨plan.add extra,⟨b.env.vis,b.env.va,b.env.old,b.keeps,lo,hi,m.pool.est.add est,pass,
    shared_eq M lo (sub_trans hi b.vis.sub) (sub_sd _ _) full⟩,
    sub_trans m.sub le,path,sub_trans (sub_trans e s) rem,?_,bd,full,length,?_,?_,?_⟩
  · have := p.skips; sets
  · rcases alt with a|a
    · rw [a]
      have := shared_mono M B (show ((U \ B) \ D) ∩ cone V F Q ⊆
        (((U \ I) \ B) \ z.focus) ∩ cone V F Q by sets)
      have := m.held
      omega
    rw [a]
    have := shared_mono M B (show X ⊆ (((U \ I) \ B) \ z.focus) ∩ cone V F T from
      fun _ h => ⟨access h,p.inside h⟩)
    omega
  · intro i now skip
    by_cases earlier : i ∈ Q
    · rw [m.path.strict_eq path le i earlier]
      simp only [Forecast.add]
      have := est.nn (Q \ G i)
      have := shared_mono M B (show ((U \ B) \ D) ∩ F i ⊆ (((U \ I) \ B) \ z.focus) ∩ F i by sets)
      have := m.walk _ earlier skip
      omega
    have a : Q' = T := alt.resolve_left (by intro u; exact earlier (u ▸ now))
    have through := m.path.prior path le now earlier
    simp only [Forecast.add]
    have := est.nn (Q' \ G i)
    have := m.pool.est.mono (show Q ⊆ Q' \ G i by sets)
    have inX := sub_trans p.inside (cone.le (F:=F) (show i ∈ T by rwa [← a]))
    have := shared_mono M B
      (show X ⊆ (((U \ I) \ B) \ z.focus) ∩ F i by sets)
    have := n_mono (sub_sd Q' (G i))
    have := shared_cap M be (sub_trans (sub_trans p.piece.1 s) rem)
    omega
  · simp only [Forecast.add]
    have := est.mono ge
    have := m.pool.est.mono le
    omega
end Depth.Oracle
