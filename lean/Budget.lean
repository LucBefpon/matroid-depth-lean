/-
Budgets for the depth-sensitive oracle lower bound. A singleton
piece is charged one unit and a larger group piece is charged two.
-/
import DualCost
set_option autoImplicit false
namespace Depth.Oracle
variable {α : Type} [Ground α]
variable {M N L : Mat α}
variable {A B C D E X Y Z U V W P Q R T I J K : S α} {F G : α → S α}
variable {i j k x y z v w : α} {d h t : Int}
variable {f : S α → Int} {a b c p q : Int} {g m l : Nat}

def room (k : Nat) := 2 * (2 : Int)^k
def slots (g : Nat) (w : Int) := room (4*g-w.toNat / 2)

theorem room_two (k : Nat) : 2 ≤ room k := by
  unfold room
  have := pow_two_bigger k
  omega

theorem room_le {u v : Nat} (h : u ≤ v) : room u ≤ room v := by
  unfold room
  have := pow_two_mono h
  omega

theorem room_succ (u : Nat) : room (u+1) = 2 * room u := by
  unfold room
  rw [Int.pow_succ]; omega

theorem more_room {u v : Nat} (h : room u < room v) :
    2 * room u ≤ room v := by
  have a : u+1 ≤ v := by
    by_cases e : v ≤ u
    · have := room_le e; omega
    omega
  rw [← room_succ]; exact room_le a

theorem reserve_gap (k i j : Nat) (h : i+k ≤ j) :
    (k : Int) * room i ≤ room j - room i := by
  have y := Int.mul_le_mul_of_nonneg_right (pow_two_bigger k)
    (show 0 ≤ room i by have := room_two i; omega)
  have l : (2 : Int)^k * room i = room (i+k) := by
    unfold room
    rw [Int.mul_left_comm,← Int.pow_add,Nat.add_comm]
  rw [l,Int.add_mul,Int.one_mul] at y
  have := room_le h
  omega

theorem pay_slots (g : Nat) (w q : Int) (k : Nat) (nn : 0 ≤ w)
    (cst : 2 * (k : Int) ≤ q) (lim : w + q ≤ 3 * (g : Int) - 1) :
    (k : Int) * slots g (w+q) ≤ slots g w - slots g (w+q) := by
  unfold slots
  exact reserve_gap _ _ _ (by omega)

theorem early_slots (w : Int) (g : Nat) (low : w < 2 * (g : Int)) (pos : 0 < g) :
    2 * room (3*g) ≤ slots g w := by
  unfold slots
  rw [← room_succ]
  exact room_le (by omega)

theorem leftover (g : Nat) (pos : 0 < g) :
    3 * (g : Int) + 2 * (g : Int) * room g < room (2*g+1) := by
  have small := pow_two_bigger (g-1)
  have z : 2 * (g : Int) ≤ (2 : Int)^g := by
    have p := Int.pow_succ (2 : Int) (g-1)
    rw [show (g-1).succ = g by omega] at p
    omega
  have y := Int.mul_le_mul_of_nonneg_right z
    (show 0 ≤ room g by have := room_two g; omega)
  have r : (2 : Int)^g * room g = room (2*g) := by
    unfold room
    rw [Int.mul_left_comm,← Int.pow_add,Nat.two_mul]
  rw [r] at y
  rw [room_succ]
  have l := pow_two_bigger (2*g)
  change _ < 2 * (2 * (2 : Int)^(2*g))
  unfold room at y ⊢
  omega

theorem leftovers_small (g : Nat) (w : Int) (pos : 0 < g) (lim : w ≤ 3 * (g : Int) - 1)
    (n : Int) (s : n ≤ 2 * (g : Int) * room g) :
    n + w < slots g w ∧ n + w < room (3*g) ∧ n < room (3*g) := by
  have a := leftover g pos
  have b : room (2*g+1) ≤ slots g w := room_le (by omega)
  have c := room_le (show 2*g+1 ≤ 3*g by omega)
  omega

end Depth.Oracle
