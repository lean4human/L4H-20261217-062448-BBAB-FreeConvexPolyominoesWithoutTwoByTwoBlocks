import PolyominoOrbits
import BurnsideArithmetic
import Mathlib.GroupTheory.GroupAction.FixedPoints

namespace PolyominoCount

open DihedralGroup MulAction
open scoped BigOperators

private theorem conjFixedCard {Γ X : Type*} [Group Γ] [MulAction Γ X] (g h : Γ) :
    Nat.card (fixedBy X (h * g * h⁻¹)) = Nat.card (fixedBy X g) := by
  let f : ↥(fixedBy X g) ≃ ↥(fixedBy X (h*g*h⁻¹)) := {
    toFun := fun a => ⟨h • a.1, by
      change (h*g*h⁻¹) • (h • a.1) = h • a.1
      rw [mul_smul, inv_smul_smul, mul_smul, a.2]⟩
    invFun := fun b => ⟨h⁻¹ • b.1, by
      have hb : (h*g*h⁻¹) • b.1 = b.1 := b.2
      change g • (h⁻¹ • b.1) = h⁻¹ • b.1
      calc
        g • (h⁻¹ • b.1) = (g*h⁻¹) • b.1 := smul_smul _ _ _
        _ = h⁻¹ • ((h*g*h⁻¹) • b.1) := by rw [← mul_smul]; congr 1; group
        _ = h⁻¹ • b.1 := congrArg (h⁻¹ • ·) hb⟩
    left_inv a := Subtype.ext (inv_smul_smul h a.1)
    right_inv b := Subtype.ext (smul_inv_smul h b.1) }
  exact Nat.card_congr f.symm

noncomputable def fixedCount (k : ℕ) (g : DihedralGroup 4) : ℕ :=
  Nat.card (fixedBy (Eligible k) g)

private theorem quarter_sym (k : ℕ) : fixedCount k (r 3) = fixedCount k (r 1) := by
  have h : (r 1 : DihedralGroup 4)⁻¹ = r 3 := by rw [inv_r]; rfl
  unfold fixedCount
  rw [← h, fixedBy_inv]

private theorem reflected_sym (k : ℕ) (j : ZMod 4) :
    fixedCount k (sr (j+2)) = fixedCount k (sr j) := by
  have he : (r 1 : DihedralGroup 4) * sr j * (r 1)⁻¹ = sr (j+2) := by
    rw [inv_r, r_mul_sr, sr_mul_r]
    congr 1
    have hinv : (-1 : ZMod 4) + -1 = 2 := by decide
    simp only [sub_eq_add_neg, add_assoc, hinv]
  rw [← he]
  exact conjFixedCard (X := Eligible k) _ _

private theorem sum_dihedral {α : Type*} [AddCommMonoid α] (f : DihedralGroup 4 → α) :
    (∑ g, f g) = (f (r 0) + f (r 1) + f (r 2) + f (r 3)) +
      (f (sr 0) + f (sr 1) + f (sr 2) + f (sr 3)) := by
  let eqv : DihedralGroup 4 ≃ ZMod 4 ⊕ ZMod 4 := equivSum
  calc
    (∑ g, f g) = ∑ e, f (eqv.symm e) :=
      Fintype.sum_equiv eqv _ _ (fun g => by simp)
    _ = _ := by
      rw [Fintype.sum_sum_type]
      change (∑ i : Fin 4, f (r i)) + (∑ i : Fin 4, f (sr i)) = _
      rw [Fin.sum_univ_four, Fin.sum_univ_four]
      rfl

theorem counted_shapes_of_fixed_counts (k : ℕ)
    (identityCount : 2 * (fixedCount k (r 0) : ℤ) = identityTwice k)
    (quarterCount : (fixedCount k (r 1) : ℤ) = quarter k)
    (halfCount : (fixedCount k (r 2) : ℤ) = half k)
    (axisCount : (fixedCount k (sr 0) : ℤ) = axis k)
    (diagonalCount : (fixedCount k (sr 1) : ℤ) = diagonal k) :
    trees37 k + penalty37 k = 2^k + 2^(k/2) := by
  have h := burnside_trees k
  change (∑ g, fixedCount k g) = 8 * trees37 k at h
  rw [sum_dihedral, quarter_sym k, show sr (2 : ZMod 4) = sr (0+2) by rfl,
    reflected_sym k 0, show sr (3 : ZMod 4) = sr (1+2) by rfl, reflected_sym k 1] at h
  have hz := congrArg (fun n : ℕ => (n : ℤ)) h
  push_cast at hz
  have ha := burnside k
  rw [← identityCount, ← quarterCount, ← halfCount, ← axisCount, ← diagonalCount] at ha
  exact_mod_cast (show (trees37 k : ℤ) + (penalty37 k : ℤ) = 2^k + 2^(k/2) by linarith)

end PolyominoCount
