import ShapeClassification
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace PolyominoCount

open SimpleGraph

private def swapCell : Cell37 ≃ Cell37 where
  toFun p := (p.2,p.1)
  invFun p := (p.2,p.1)
  left_inv p := by cases p; rfl
  right_inv p := by cases p; rfl

private def flipCell : Cell37 ≃ Cell37 where
  toFun := reflect37
  invFun := reflect37
  left_inv p := by ext <;> simp [reflect37]
  right_inv p := by ext <;> simp [reflect37]

private theorem mem_image_equiv (s : Shape37) (e : Cell37 ≃ Cell37) (p : Cell37) :
    p ∈ s.image e ↔ e.symm p ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x,hx,rfl⟩
    simpa using hx
  · intro h
    exact ⟨e.symm p, h, e.apply_symm_apply p⟩

private theorem tree_swap {s : Shape37} (hs : tree37 s) : tree37 (s.image swapCell) := by
  have key (p : Cell37) : p ∈ s.image swapCell ↔ (p.2,p.1) ∈ s :=
    mem_image_equiv s swapCell p
  obtain ⟨cols,rows,square⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq row ord
    rw [key] at hp hq ⊢
    exact rows _ hp _ hq row ord
  · intro p hp q hq col ord
    rw [key] at hp hq ⊢
    exact cols _ hp _ hq col ord
  · intro p hp e n en
    rw [key] at hp e n en
    exact square _ hp n e en

theorem tree_reflect {s : Shape37} (hs : tree37 s) : tree37 (F37 s) := by
  have key (p : Cell37) : p ∈ F37 s ↔ (-p.1,p.2) ∈ s :=
    mem_image_equiv s flipCell p
  obtain ⟨cols,rows,square⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq eq ord
    rw [key] at hp hq ⊢
    exact cols _ hp _ hq (by omega) ord
  · intro p hp q hq eq ord
    rw [key] at hp hq ⊢
    obtain ⟨a,b⟩ := p
    obtain ⟨c,d⟩ := q
    change b = d at eq
    subst d
    exact row_interval ⟨cols,rows,square⟩ hq hp (by simp; omega) (by simp)
  · intro p hp right above corner
    rw [key] at hp right above corner
    have hx : -(p.1+1)+1 = -p.1 := by omega
    have hE : (-(p.1+1)+1,p.2) ∈ s := by rw [hx]; exact hp
    have hNE : (-(p.1+1)+1,p.2+1) ∈ s := by rw [hx]; exact above
    exact square (-(p.1+1),p.2) right hE corner hNE

theorem tree_turn {s : Shape37} (hs : tree37 s) : tree37 (R37 s) := by
  have eq : R37 s = F37 (s.image swapCell) := by
    unfold R37 F37
    rw [Finset.image_image]
    rfl
  rw [eq]
  exact tree_reflect (tree_swap hs)

end PolyominoCount
