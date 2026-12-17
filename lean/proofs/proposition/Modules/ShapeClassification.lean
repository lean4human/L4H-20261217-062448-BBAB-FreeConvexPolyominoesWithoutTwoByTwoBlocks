import GenerationComplete

namespace PolyominoCount

open scoped Classical

theorem fixed_shape_normalized {k : ℕ} {s : Shape37} (h : s ∈ fixed37 k) : norm37 s = s := by
  cases k with
  | zero =>
    have hs : s = {(0,0)} := by simpa [fixed37] using h
    rw [hs]
    simp [norm37, offset37, low37, translate37, move37]
  | succ k =>
    simp only [fixed37, Finset.mem_biUnion, Finset.mem_image] at h
    obtain ⟨shape, hshape, grown, hgrown, rfl⟩ := h
    have hn : grown.Nonempty := by
      simp only [step37, Finset.mem_image] at hgrown
      obtain ⟨cell, hcell, rfl⟩ := hgrown
      exact ⟨cell, Finset.mem_insert_self _ _⟩
    exact norm_idempotent hn

theorem mem_eligible_iff (k : ℕ) (s : Shape37) :
    s ∈ (fixed37 k).filter tree37 ↔
    s.card = k+1 ∧ (cellGraph s).Connected ∧ tree37 s ∧ norm37 s = s := by
  constructor
  · intro h
    obtain ⟨hfix, htree⟩ := Finset.mem_filter.mp h
    exact ⟨(fixed_shape hfix).1, (fixed_shape hfix).2, htree, fixed_shape_normalized hfix⟩
  · rintro ⟨hcard,hconn,htree,hnorm⟩
    apply Finset.mem_filter.mpr
    exact ⟨hnorm ▸ norm_mem_fixed_of_tree k hcard ⟨hconn, cellGraph_acyclic htree⟩, htree⟩

theorem tree_translate {s : Shape37} (hs : tree37 s) (d : Cell37) :
    tree37 (translate37 d s) := by
  have mem (p : Cell37) : p ∈ translate37 d s ↔ (p.1 - d.1, p.2 - d.2) ∈ s := by
    change (p ∈ s.image (move37 d)) ↔ _
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa [move37] using hx
    · intro hp
      exact ⟨_, hp, Prod.ext (by simp [move37]) (by simp [move37])⟩
  rcases hs with ⟨cols,rows,noSquare⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq hcol horder
    rw [mem] at hp hq ⊢
    convert cols _ hp _ hq (by omega) (by omega) using 1
    congr 1 <;> simp <;> omega
  · intro p hp q hq hrow horder
    rw [mem] at hp hq ⊢
    convert rows _ hp _ hq (by omega) (by omega) using 1
    congr 1 <;> simp <;> omega
  · intro p hp hright hup hdiag
    rw [mem] at hp hright hup hdiag
    have hE : (p.1-d.1+1,p.2-d.2) ∈ s := by convert hright using 1 <;> congr 1 <;> omega
    have hN : (p.1-d.1,p.2-d.2+1) ∈ s := by convert hup using 1 <;> congr 1 <;> omega
    have hNE : (p.1-d.1+1,p.2-d.2+1) ∈ s := by convert hdiag using 1 <;> congr 1 <;> omega
    exact noSquare (p.1-d.1,p.2-d.2) hp hE hN hNE

end PolyominoCount
