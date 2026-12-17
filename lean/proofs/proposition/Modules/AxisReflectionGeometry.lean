import PolyominoFixedCounts
import PathGeometry

namespace PolyominoCount

open SimpleGraph DihedralGroup MulAction

/-- An axis reflection that fixes a normalized shape lifts to reflection across
a vertical line with integral or half-integral horizontal coordinate. -/
theorem axis_reflection {k : ℕ} (a : ↥(fixedBy (Eligible k) (sr 0 : DihedralGroup 4))) :
    ∃ d : ℤ, ∀ p ∈ a.1.1, (d-p.1,p.2) ∈ a.1.1 := by
  classical
  let s := a.1.1
  let d := offset37 (symShape (sr 0) s)
  have hfix : (sr 0 : DihedralGroup 4) • a.1 = a.1 := a.2
  have hnorm : norm37 (symShape (sr 0) s) = s := congrArg Subtype.val hfix
  let reflect : Cell37 → Cell37 := fun p => (d.1-p.1,d.2+p.2)
  have heq : s.image reflect = s := by
    calc
      s.image reflect = translate37 d (symShape (sr 0) s) := ?_
      _ = s := hnorm
    change s.image reflect = (s.image reflect37).image (move37 d)
    rw [Finset.image_image]
    congr 1
    funext p
    ext <;> dsimp [reflect, reflect37, move37] <;> omega
  have hnonempty : s.Nonempty := by
    have hshape : s ∈ eligibleShapes k := a.1.2
    have hcard := (fixed_shape (Finset.mem_filter.mp hshape).1).1
    exact Finset.card_pos.mp (by omega)
  let top := (s.image Prod.snd).max' (hnonempty.image _)
  have bound (p : Cell37) (hp : p ∈ s) : p.2 ≤ top :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  obtain ⟨p, hp, htop⟩ := Finset.mem_image.mp
    (show top ∈ s.image Prod.snd from Finset.max'_mem _ _)
  have hr := Finset.mem_image_of_mem reflect hp
  rw [heq] at hr
  have le := bound (reflect p) hr
  have hp' : p ∈ s.image reflect := heq.symm ▸ hp
  obtain ⟨q, hq, he⟩ := Finset.mem_image.mp hp'
  have ge := bound q hq
  have hy := congrArg Prod.snd he
  dsimp [reflect] at le hy
  have hd : d.2 = 0 := by omega
  refine ⟨d.1, fun q hq => ?_⟩
  have hm := Finset.mem_image_of_mem reflect hq
  rw [heq] at hm
  simpa [reflect, hd] using hm

/-- If the reflection axis is between grid columns, every cell lies in one row. -/
theorem axis_half_integral_one_row {s : Shape37} (ht : tree37 s) (a : ℤ)
    (hs : ∀ p ∈ s, (2*a+1-p.1,p.2) ∈ s) :
    ∀ p ∈ s, ∀ q ∈ s, p.2 = q.2 := by
  have bridges (p : Cell37) (hp : p ∈ s) : (a,p.2) ∈ s ∧ (a+1,p.2) ∈ s := by
    have hr := hs p hp
    have hp' : (p.1,p.2) ∈ s := hp
    by_cases h : p.1 ≤ a
    · exact ⟨row_interval ht hp' hr (by omega) (by omega),
        row_interval ht hp' hr (by omega) (by omega)⟩
    · exact ⟨row_interval ht hr hp' (by omega) (by omega),
        row_interval ht hr hp' (by omega) (by omega)⟩
  intro p hp q hq
  exact col_intersection_unique ht (show a < a+1 by omega)
    (bridges p hp).1 (bridges p hp).2 (bridges q hq).1 (bridges q hq).2

/-- If the reflection axis occupies a grid column, only one row can contain
off-axis cells. -/
theorem axis_integral_off_axis_row {s : Shape37} (ht : tree37 s) (a : ℤ)
    (hs : ∀ p ∈ s, (2*a-p.1,p.2) ∈ s) :
    (∀ p ∈ s, (a,p.2) ∈ s) ∧
      (∀ p ∈ s, ∀ q ∈ s, p.1 ≠ a → q.1 ≠ a → p.2 = q.2) := by
  have crosses (p : Cell37) (hp : p ∈ s) : (a,p.2) ∈ s := by
    have hr := hs p hp
    have hp' : (p.1,p.2) ∈ s := hp
    by_cases h : p.1 ≤ a
    · exact row_interval ht hp' hr (by omega) (by omega)
    · exact row_interval ht hr hp' (by omega) (by omega)
  have beyond (p : Cell37) (hp : p ∈ s) (hx : p.1 ≠ a) : (a+1,p.2) ∈ s := by
    have hr := hs p hp
    have hp' : (p.1,p.2) ∈ s := hp
    by_cases h : p.1 ≤ a
    · exact row_interval ht hp' hr (by omega) (by omega)
    · exact row_interval ht hr hp' (by omega) (by omega)
  exact ⟨crosses, fun p hp q hq hpn hqn =>
    col_intersection_unique ht (show a < a+1 by omega)
      (crosses p hp) (beyond p hp hpn) (crosses q hq) (beyond q hq hqn)⟩

private theorem projection_min (s : Shape37) (f : Cell37 → ℤ) (hn : s.Nonempty) :
    (∃ p ∈ s, f p = low37 f s) ∧ ∀ p ∈ s, low37 f s ≤ f p := by
  unfold low37
  rw [dite_eq_left hn]
  exact ⟨Finset.mem_image.mp (Finset.min'_mem _ _),
    fun p hp => Finset.min'_le _ _ (Finset.mem_image_of_mem f hp)⟩

theorem normalized_coordinate_bounds {s : Shape37} (hn : s.Nonempty)
    (he : norm37 s = s) :
    (∃ p ∈ s, p.1 = 0) ∧ (∃ p ∈ s, p.2 = 0) ∧
      ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  obtain ⟨⟨x,hx,ex⟩, lowerX⟩ := projection_min s Prod.fst hn
  obtain ⟨⟨y,hy,ey⟩, lowerY⟩ := projection_min s Prod.snd hn
  have shift (p : Cell37) (hp : p ∈ s) : move37 (offset37 s) p ∈ s := by
    have hm : move37 (offset37 s) p ∈ norm37 s := Finset.mem_image_of_mem _ hp
    rw [he] at hm
    exact hm
  refine ⟨⟨_,shift x hx,by simp [move37, offset37, ex]⟩,
    ⟨_,shift y hy,by simp [move37, offset37, ey]⟩,?_⟩
  intro p hp
  have h' : p ∈ norm37 s := he.symm ▸ hp
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h'
  have hxq := lowerX q hq
  have hyq := lowerY q hq
  change low37 Prod.fst s ≤ q.1 at hxq
  change low37 Prod.snd s ≤ q.2 at hyq
  dsimp [move37, offset37]
  omega

private theorem rightmost_reflection {s : Shape37} {d : ℤ}
    (he : ∀ p ∈ s, (d-p.1,p.2) ∈ s) (hmin : ∃ p ∈ s, p.1 = 0)
    (hbound : ∀ p ∈ s, 0 ≤ p.1) :
    (∃ p ∈ s, p.1 = d) ∧ ∀ p ∈ s, p.1 ≤ d := by
  obtain ⟨p,hp,ex⟩ := hmin
  refine ⟨⟨_,he p hp,by dsimp; omega⟩,?_⟩
  intro p hp
  have h := hbound _ (he p hp)
  dsimp at h
  omega

/-- The three types of normalized axis-reflection fixed shapes. Coordinates and
intervals are expressed directly so the classification applies to the frozen generator. -/
theorem axis_support_model {k : ℕ} (a : ↥(fixedBy (Eligible k) (sr 0 : DihedralGroup 4))) :
    let s := a.1.1
    (∃ h : ℤ, 0 ≤ h ∧ ∀ p : Cell37, p ∈ s ↔ p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ h) ∨
    (∃ d : ℤ, 0 ≤ d ∧ d % 2 = 1 ∧
      ∀ p : Cell37, p ∈ s ↔ p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ d) ∨
    ∃ w b h : ℤ, 0 < w ∧ 0 ≤ b ∧ b ≤ h ∧
      ∀ p : Cell37, p ∈ s ↔
        (p.1 = w ∧ 0 ≤ p.2 ∧ p.2 ≤ h) ∨ (p.2 = b ∧ 0 ≤ p.1 ∧ p.1 ≤ 2*w) := by
  classical
  let s := a.1.1
  change (_ ∨ _ ∨ _)
  have hs : s ∈ eligibleShapes k := a.1.2
  obtain ⟨hfix,htree⟩ := Finset.mem_filter.mp hs
  have hsize := (fixed_shape hfix).1
  have hnonempty : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hminX,hminY,lower⟩ := normalized_coordinate_bounds hnonempty
    (fixed_shape_normalized hfix)
  obtain ⟨d,href⟩ := axis_reflection a
  obtain ⟨⟨right,hRight,eRight⟩, upper⟩ := rightmost_reflection href hminX (fun p hp => (lower p hp).1)
  have hd : 0 ≤ d := eRight ▸ (lower right hRight).1
  let h := (s.image Prod.snd).max' (hnonempty.image _)
  have hyn (p : Cell37) (hp : p ∈ s) : p.2 ≤ h :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  obtain ⟨top,htop,etop⟩ := Finset.mem_image.mp
    (show h ∈ s.image Prod.snd from Finset.max'_mem _ _)
  obtain ⟨bot,hbot,ebot⟩ := hminY
  by_cases parity : d % 2 = 0
  · let w := d/2
    have hw : d = 2*w := by dsimp [w]; omega
    rw [hw] at href upper eRight
    obtain ⟨crosses,onlyRow⟩ := axis_integral_off_axis_row htree w href
    have bottom : (w,0) ∈ s := by simpa only [ebot] using crosses bot hbot
    have summit : (w,h) ∈ s := by simpa only [etop] using crosses top htop
    by_cases wz : w = 0
    · left
      refine ⟨h, etop ▸ (lower top htop).2, fun p => ?_⟩
      constructor
      · intro hp
        have hx := upper p hp
        have hlo := lower p hp
        exact ⟨by omega, hlo.2, hyn p hp⟩
      · rintro ⟨hx,hl,hr⟩
        have hm := col_interval htree bottom summit hl hr
        have e : ((w,p.2) : Cell37) = p := Prod.ext (wz.trans hx.symm) rfl
        rwa [e] at hm
    · right; right
      let b := right.2
      have wpos : 0 < w := by omega
      have hright : (2*w,b) ∈ s := by simpa only [← eRight, Prod.eta] using hRight
      have hleft : (0,b) ∈ s := by
        have hm := href (2*w,b) hright
        have e : 2*w-(2*w,b).1 = 0 := by dsimp; omega
        rwa [e] at hm
      refine ⟨w,b,h,wpos,(lower right hRight).2,hyn right hRight,fun p => ?_⟩
      constructor
      · intro hp
        have hlo := lower p hp
        by_cases he : p.1 = w
        · exact Or.inl ⟨he,hlo.2,hyn p hp⟩
        · have hy := onlyRow p hp right hRight he (by omega)
          exact Or.inr ⟨hy,hlo.1,upper p hp⟩
      · rintro (⟨he,hlo,hup⟩ | ⟨he,hlo,hup⟩)
        · have hm := col_interval htree bottom summit hlo hup
          simpa only [← he, Prod.eta] using hm
        · have hm := row_interval htree hleft hright hlo hup
          simpa only [← he, Prod.eta] using hm
  · right; left
    let w := d/2
    have hw : d = 2*w+1 := by dsimp [w]; omega
    have srow := axis_half_integral_one_row htree w (hw ▸ href)
    have hy (p : Cell37) (hp : p ∈ s) : p.2 = 0 := (srow p hp bot hbot).trans ebot
    obtain ⟨left,hLeft,eLeft⟩ := hminX
    have el : left = (0,0) := Prod.ext eLeft (hy left hLeft)
    have er : right = (d,0) := Prod.ext eRight (hy right hRight)
    have hleft : (0,0) ∈ s := el ▸ hLeft
    have hright : (d,0) ∈ s := er ▸ hRight
    refine ⟨d,hd,by omega,fun p => ?_⟩
    constructor
    · exact fun hp => ⟨hy p hp,(lower p hp).1,upper p hp⟩
    · rintro ⟨he,hlo,hup⟩
      have hm := row_interval htree hleft hright hlo hup
      simpa only [← he, Prod.eta] using hm

end PolyominoCount
