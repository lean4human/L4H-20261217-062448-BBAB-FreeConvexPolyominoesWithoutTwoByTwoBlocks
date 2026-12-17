import FixedShapes

namespace PolyominoCount

private theorem shift_min (s : Shape37) (f : Cell37 → ℤ) (hs : s.Nonempty) :
    (∃ p ∈ s, f p = low37 f s) ∧ ∀ p ∈ s, low37 f s ≤ f p := by
  unfold low37
  rw [dite_eq_left hs]
  exact ⟨Finset.mem_image.mp (Finset.min'_mem _ _),
    fun p hp => Finset.min'_le _ _ (Finset.mem_image_of_mem f hp)⟩

private theorem low_of_min (s : Shape37) (f : Cell37 → ℤ) (z : ℤ)
    (attained : ∃ p ∈ s, f p = z) (bound : ∀ p ∈ s, z ≤ f p) : low37 f s = z := by
  obtain ⟨p,hp,he⟩ := attained
  obtain ⟨⟨q,hq,hqeq⟩, lower⟩ := shift_min s f ⟨p,hp⟩
  exact le_antisymm (he ▸ lower p hp) (hqeq ▸ bound q hq)

private theorem low_translate {s : Shape37} (hs : s.Nonempty) (f : Cell37 → ℤ)
    (d : Cell37) (z : ℤ) (h : ∀ p, f (move37 d p) = f p + z) :
    low37 f (translate37 d s) = low37 f s + z := by
  apply low_of_min
  · obtain ⟨p,hp,he⟩ := (shift_min s f hs).1
    exact ⟨move37 d p, Finset.mem_image_of_mem _ hp, by rw [h, he]⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rw [h]
    have hle := (shift_min s f hs).2 q hq
    omega

theorem translate_translate (a b : Cell37) (s : Shape37) :
    translate37 a (translate37 b s) = translate37 (move37 a b) s := by
  unfold translate37
  rw [Finset.image_image]
  congr 1
  funext p
  ext <;> simp [move37] <;> omega

theorem norm_translate (d : Cell37) {s : Shape37} (hs : s.Nonempty) :
    norm37 (translate37 d s) = norm37 s := by
  unfold norm37
  rw [translate_translate]
  have x := low_translate hs Prod.fst d d.1 (fun _ => rfl)
  have y := low_translate hs Prod.snd d d.2 (fun _ => rfl)
  congr 1
  ext <;> simp [move37, offset37, x, y]

theorem norm_idempotent {s : Shape37} (hs : s.Nonempty) : norm37 (norm37 s) = norm37 s :=
  norm_translate _ hs

theorem norm_equal_iff_translation {s t : Shape37} (hs : s.Nonempty) :
    norm37 s = norm37 t ↔ ∃ d, translate37 d s = t := by
  constructor
  · intro e
    let b := (- (offset37 t).1, - (offset37 t).2)
    refine ⟨move37 b (offset37 s), ?_⟩
    rw [← translate_translate]
    change translate37 b (norm37 s) = t
    rw [e]
    unfold norm37
    rw [translate_translate]
    have hzero : move37 b (offset37 t) = (0,0) := by ext <;> simp [move37, b]
    rw [hzero]
    have hm : move37 (0,0) = id := by
      funext p
      ext <;> simp [move37]
    simp [translate37, hm]
  · rintro ⟨d,rfl⟩
    exact (norm_translate d hs).symm

end PolyominoCount
