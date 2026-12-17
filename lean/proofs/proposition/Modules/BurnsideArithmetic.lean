import Target
import Mathlib.Tactic

namespace PolyominoCount

/-- Twice the number of fixed polyominoes under the identity, at size `k + 1`. -/
def identityTwice (k : ℕ) : ℤ :=
  2 ^ (k + 4) - ((k + 1 : ℤ) ^ 3 - (k + 1 : ℤ) ^ 2 + 10 * (k + 1) + 4)

def quarter (k : ℕ) : ℤ := if k % 4 = 0 then 1 else 0

def half (k : ℕ) : ℤ :=
  let m : ℤ := (k / 2 : ℕ)
  if k % 2 = 0 then 2 ^ (k / 2 + 2) - 3 * m - 3 else 2 ^ (k / 2 + 3) - 4 * m - 6

def axis (k : ℕ) : ℤ :=
  let m : ℤ := (k / 2 : ℕ)
  if k % 2 = 0 then m ^ 2 + 1 else m * (m + 1) + 2

def diagonal (k : ℕ) : ℤ :=
  if k % 2 = 0 then 2 ^ (k / 2 + 1) - (k / 2 : ℕ) - 1 else 0

/-- The sum of the eight predicted fixed-point counts gives the proposed formula. -/
theorem burnside (k : ℕ) :
    identityTwice k + 2 * half k + 4 * (quarter k + axis k + diagonal k) =
      16 * (2 ^ k + 2 ^ (k / 2) - (penalty37 k : ℤ)) := by
  let q := k / 4
  have hk : k = 4 * q + k % 4 := by omega
  have hr : k % 4 < 4 := Nat.mod_lt _ (by decide)
  have parity : k % 2 = (k % 4) % 2 := by omega
  have divFour : (k : ℤ) / 4 = q := by rfl
  have divTwo : (k : ℤ) / 2 = 2 * (q : ℤ) + ((k % 4) / 2 : ℕ) := by omega
  interval_cases h : k % 4
  all_goals
    norm_num at parity divTwo
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hk
    push_cast at hcast
    simp [identityTwice, quarter, half, axis, diagonal, penalty37, h, parity, pow_add]
    rw [divTwo, divFour, hcast]
    ring

end PolyominoCount
