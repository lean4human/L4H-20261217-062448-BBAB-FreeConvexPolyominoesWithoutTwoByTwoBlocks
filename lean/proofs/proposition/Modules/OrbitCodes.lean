import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

namespace PolyominoCount

open MulAction
open scoped BigOperators

variable (Γ X : Type*) [Group Γ] [MulAction Γ X] [Fintype Γ] [Fintype X] [DecidableEq X]

def orbitCode (x : X) : Finset X := Finset.univ.image (fun g : Γ => g • x)

def orbitCodes : Finset (Finset X) := Finset.univ.image (orbitCode Γ X)

omit [Fintype X] in
private theorem mem_code {x y : X} : y ∈ orbitCode Γ X x ↔ y ∈ orbit Γ x := by
  simp [orbitCode, mem_orbit_iff]

omit [Fintype X] in
private theorem code_eq_iff (x y : X) : orbitCode Γ X x = orbitCode Γ X y ↔
    (orbitRel Γ X).r x y := by
  constructor
  · intro he
    exact orbitRel_apply.mpr ((mem_code Γ X).mp (he ▸ (mem_code Γ X).mpr (mem_orbit_self x)))
  · intro h
    have hm := orbitRel_apply.mp h
    ext z
    rw [mem_code, mem_code, orbit_eq_iff.mpr hm]

noncomputable def orbitQuotientEquivCodes : Quotient (orbitRel Γ X) ≃ ↥(orbitCodes Γ X) := by
  let f : Quotient (orbitRel Γ X) → ↥(orbitCodes Γ X) :=
    Quotient.lift (fun x => ⟨orbitCode Γ X x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩)
      (fun x y h => Subtype.ext ((code_eq_iff Γ X x y).mpr h))
  apply Equiv.ofBijective f
  constructor
  · intro a b
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y =>
        intro he
        exact Quotient.sound ((code_eq_iff Γ X x y).mp (congrArg Subtype.val he))
  · intro s
    obtain ⟨x,_,he⟩ := Finset.mem_image.mp s.2
    exact ⟨Quotient.mk'' x, Subtype.ext he⟩

theorem burnside_codes :
    (∑ g : Γ, Nat.card (fixedBy X g)) = (orbitCodes Γ X).card * Fintype.card Γ := by
  classical
  let e := orbitQuotientEquivCodes Γ X
  let _ := Fintype.ofEquiv ↥(orbitCodes Γ X) e.symm
  let _ : ∀ g : Γ, Fintype (fixedBy X g) := fun _ => Fintype.ofFinite _
  have h := sum_card_fixedBy_eq_card_orbits_mul_card_group Γ X
  simpa only [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_coe] using h

end PolyominoCount
