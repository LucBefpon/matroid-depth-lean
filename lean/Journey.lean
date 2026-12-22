/-
Start at the first selected level, then close the inductive walk. Only the
processed levels enter the charges. At a fork, even the next level's
marks are unnecessary.
-/
import March
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}

variable {z : Tier α} {h₀ r₀ r : Int} {l : List (Tier α)}
variable {O U' J' Q' S' : S α}

theorem March.complete {h r : Int} {D U Q : S α} {J : Forecast α} {l : List (Tier α)}
    (m : March M N E A V R F G t B P h₀ r₀ D U J Q h r l)
    (b : Begin M N E A V x R F G t B P h₀ r₀)
    (g : Trip M E A x D h r l) (a : 0 ≤ h)
    (supply : Supplied M E A V x R F G t h) :
    CommonPlan M E V A R F t := by
  cases g with
  | stop => exact m.end_walk b a
  | @more D h r z l v s u c tail =>
    have be := sub_trans b.vis.base b.vis.sub
    have time : z.h ≤ h := by have := border_nn (M ／ (E \ D)) s; omega
    obtain ⟨T,X,O,I,p⟩ := supply _ v time
    have more : Supplied M E A V x R F G t z.h :=
      fun w o k => supply w o (Int.le_trans k time)
    have z' := p.below v be m.rem s m.bound u
    by_cases le : Q ⊆ T
    · obtain ⟨J',q⟩ := m.advance b p v s time c z'.1 z'.2 le (sub_refl _) (Or.inr rfl)
      exact q.complete b tail v.cc.2.2 more
    by_cases ge : T ⊆ Q
    · obtain ⟨J',q⟩ := m.advance b p v s time c z'.1 z'.2 (sub_refl _) ge (Or.inl rfl)
      exact q.complete b tail v.cc.2.2 more
    exact m.fork b p v s time c z'.2 le ge
termination_by l.length

theorem Parcel.begin_walk (s : Scene M N E A V x R F G t)
    (p : Parcel M E A V R F G t z P X O I)
    (u : Offered M E A x z) (enough : z.price ≤ z.score + credit l) :
    ∃ B J, Begin M N E A V x R F G t B P z.h z.r ∧
      March M N E A V R F G t B P z.h z.r z.focus (V \ I) J P z.h z.next l := by
  let B := E \ (z.focus ∪ (O ∪ I))
  have be : B ⊆ E := sub_sd _ _
  have v : Visible M N E V B := p.fixed u s
  have ext := p.scope
  have e := u.summ.1
  have q := u.sub
  have diff : E \ B = z.focus ∪ (O ∪ I) := by unfold B; sets
  have keep : A ⊆ B := by
    have := u.safe
    have := sub_trans s.vis.base s.vis.sub
    unfold B; sets
  have bg : Begin M N E A V x R F G t B P z.h z.r := by
    refine ⟨s,v,keep,p.path,?_,?_,?_,?_⟩
    · have := p.short; omega
    · rw [diff]; unfold Tier.r; have := p.bd; omega
    · rw [diff]; exact p.tree
    · rw [diff]; exact p.safe
  have into := p.visible u s.scope
  obtain ⟨J,j,marks,valid⟩ := p.marks
  have base := v.base
  have vis := v.sub
  have lo : B ⊆ V \ I := by unfold B at *; sets
  have hi := sub_trans (sub_sd V I) vis
  have rest : ((V \ I) \ B) \ z.focus = O := by
    have := p.dj
    have := p.skips
    unfold B; sets
  have full : shared M B (((V \ I) \ B) \ z.focus) = border M E (E \ B) := by
    rw [diff,rest]; exact p.full
  have pool : Pool M N E A V B (V \ I) R F G J :=
    ⟨s.vis,s.va,s.old,keep,lo,sub_sd _ _,j,
      fun L g => valid L g V R (sub_refl _) s.vis.base into (sub_refl _),
      shared_eq M lo hi (sub_sd _ _) full⟩
  refine ⟨B,J,bg,pool,sub_refl _,p.path,?_,?_,?_,full,?_,?_,?_,?_⟩
  · rw [diff]; exact sub_left _ _
  · have := p.skips; sets
  · rw [diff,(border_summ (sub_left _ _)).mpr p.target]; omega
  · have := p.short; omega
  · have c : X ⊆ E \ B := by rw [diff]; exact p.arm.1
    have k := border_wall M be c
    rw [diff,(border_summ p.arm.1).mpr p.arm,p.level] at k
    have := shared_mono M B (show X ⊆ O ∩ cone V F P from fun _ h => ⟨p.anchor h,p.inside h⟩)
    rw [diff,rest]
    have := p.bd
    unfold Tier.r Tier.next
    omega
  · exact fun _ h m => False.elim (m h)
  unfold Tier.price at enough
  omega

theorem Trip.rebuild (s : Scene M N E A V x R F G t)
    (g : Trip M E A x D h r l) (a : 0 ≤ h) (b : 0 ≤ r)
    (many : 4*r+h < points l)
    (supply : Supplied M E A V x R F G t h) :
    CommonPlan M E V A R F t := by
  rcases g.start b with small|big
  · have := g.available a b
    omega
  obtain ⟨z,w,time,v,steps,enough⟩ := big
  obtain ⟨P,X,O,I,p⟩ := supply _ v time
  obtain ⟨B,J,c,d⟩ := p.begin_walk s v enough
  exact d.complete c steps v.cc.2.2 (fun _ o k => supply _ o (Int.le_trans k time))

end Depth.Oracle
