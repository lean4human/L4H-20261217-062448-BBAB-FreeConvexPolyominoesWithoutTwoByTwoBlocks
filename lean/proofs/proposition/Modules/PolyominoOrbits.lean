import DihedralCells

namespace PolyominoCount

open DihedralGroup MulAction
open scoped Classical BigOperators

private theorem symShape_r0 (s : Shape37) : symShape (r 0) s = s := by
  change s.image id = s
  exact Finset.image_id

private theorem symShape_r1 (s : Shape37) : symShape (r 1) s = R37 s := rfl

private theorem symShape_r2 (s : Shape37) : symShape (r 2) s = R37 (R37 s) := by
  unfold R37
  rw [Finset.image_image]
  rfl

private theorem symShape_r3 (s : Shape37) : symShape (r 3) s = R37 (R37 (R37 s)) := by
  unfold R37
  simp only [Finset.image_image]
  apply congrArg (Finset.image · s)
  funext p
  change (p.2,-p.1) = turn37 (turn37 (turn37 p))
  ext <;> simp [turn37]

private theorem symShape_s0 (s : Shape37) : symShape (sr 0) s = F37 s := rfl

private theorem symShape_s1 (s : Shape37) : symShape (sr 1) s = R37 (R37 (R37 (F37 s))) := by
  unfold R37 F37
  simp only [Finset.image_image]
  apply congrArg (Finset.image · s)
  funext p
  change (-(-p.2),p.1) = turn37 (turn37 (turn37 (reflect37 p)))
  ext <;> simp [turn37, reflect37]

private theorem symShape_s2 (s : Shape37) : symShape (sr 2) s = R37 (R37 (F37 s)) := by
  unfold R37 F37
  simp only [Finset.image_image]
  rfl

private theorem symShape_s3 (s : Shape37) : symShape (sr 3) s = R37 (F37 s) := by
  unfold R37 F37
  rw [Finset.image_image]
  rfl

private theorem action_images (s : Shape37) :
    (Finset.univ : Finset (DihedralGroup 4)).image (fun g => norm37 (symShape g s)) = full37 s := by
  ext t
  simp only [Finset.mem_image, Finset.mem_univ, true_and, full37, Finset.mem_union,
    spins37, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨g,rfl⟩
    cases g <;> rename_i i <;> fin_cases i
    · exact Or.inl (Or.inl (congrArg norm37 (symShape_r0 s)))
    · exact Or.inl (Or.inr (Or.inl (congrArg norm37 (symShape_r1 s))))
    · exact Or.inl (Or.inr (Or.inr (Or.inl (congrArg norm37 (symShape_r2 s)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (congrArg norm37 (symShape_r3 s)))))
    · exact Or.inr (Or.inl (congrArg norm37 (symShape_s0 s)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (congrArg norm37 (symShape_s1 s)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg norm37 (symShape_s2 s)))))
    · exact Or.inr (Or.inr (Or.inl (congrArg norm37 (symShape_s3 s))))
  · rintro ((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl))
    · exact ⟨r 0, congrArg norm37 (symShape_r0 s)⟩
    · exact ⟨r 1, congrArg norm37 (symShape_r1 s)⟩
    · exact ⟨r 2, congrArg norm37 (symShape_r2 s)⟩
    · exact ⟨r 3, congrArg norm37 (symShape_r3 s)⟩
    · exact ⟨sr 0, congrArg norm37 (symShape_s0 s)⟩
    · exact ⟨sr 3, congrArg norm37 (symShape_s3 s)⟩
    · exact ⟨sr 2, congrArg norm37 (symShape_s2 s)⟩
    · exact ⟨sr 1, congrArg norm37 (symShape_s1 s)⟩

theorem trees_eq_orbit_codes (k : ℕ) : trees37 k = (orbitCodes (DihedralGroup 4) (Eligible k)).card := by
  let f : Eligible k ↪ Shape37 := ⟨Subtype.val, Subtype.val_injective⟩
  have image_code (s : Eligible k) : (orbitCode (DihedralGroup 4) (Eligible k) s).map f = full37 s.1 := by
    rw [← action_images]
    simp only [orbitCode, Finset.map_eq_image, Finset.image_image]
    rfl
  have eq : ((eligibleShapes k).image full37) =
      (orbitCodes (DihedralGroup 4) (Eligible k)).image (Finset.map f) := by
    ext code
    simp only [orbitCodes, Finset.image_image, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_def]
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨⟨s,hs⟩, image_code ⟨s,hs⟩⟩
    · rintro ⟨s,rfl⟩
      exact ⟨s.1,s.2,(image_code s).symm⟩
  have hn := congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ (Finset.map_injective f)] at hn
  exact hn

theorem burnside_trees (k : ℕ) :
    (∑ g : DihedralGroup 4, Nat.card (fixedBy (Eligible k) g)) = 8 * trees37 k := by
  have h := burnside_codes (DihedralGroup 4) (Eligible k)
  rw [← trees_eq_orbit_codes, DihedralGroup.card] at h
  simpa [Nat.mul_comm] using h

end PolyominoCount
