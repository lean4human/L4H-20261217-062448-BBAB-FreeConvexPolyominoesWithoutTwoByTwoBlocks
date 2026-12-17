import AxisReflectionGeometry
import Mathlib.Data.Int.Interval

namespace PolyominoCount

open SimpleGraph DihedralGroup MulAction

def verticalSegment (w h : ℤ) : Shape37 :=
  (Finset.Icc 0 h).image (fun t => (w,t))

def horizontalSegment (b d : ℤ) : Shape37 :=
  (Finset.Icc 0 d).image (fun t => (t,b))

private def axisCross (w b h : ℤ) : Shape37 :=
  verticalSegment w h ∪ horizontalSegment b (2*w)

theorem mem_vertical (w h : ℤ) (p : Cell37) :
    p ∈ verticalSegment w h ↔ p.1 = w ∧ 0 ≤ p.2 ∧ p.2 ≤ h := by
  simp only [verticalSegment, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl,ht⟩
  · rintro ⟨e,hl,hr⟩
    exact ⟨p.2,⟨hl,hr⟩,Prod.ext e.symm rfl⟩

theorem mem_horizontal (b d : ℤ) (p : Cell37) :
    p ∈ horizontalSegment b d ↔ p.2 = b ∧ 0 ≤ p.1 ∧ p.1 ≤ d := by
  simp only [horizontalSegment, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨rfl,ht⟩
  · rintro ⟨e,hl,hr⟩
    exact ⟨p.1,⟨hl,hr⟩,Prod.ext rfl e.symm⟩

theorem vertical_card (w h : ℤ) (hh : 0 ≤ h) :
    (verticalSegment w h).card = h.toNat + 1 := by
  rw [verticalSegment, Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.snd e),
    Int.card_Icc]
  omega

theorem horizontal_card (b d : ℤ) (hd : 0 ≤ d) :
    (horizontalSegment b d).card = d.toNat + 1 := by
  rw [horizontalSegment, Finset.card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e),
    Int.card_Icc]
  omega

private theorem cross_card (w b h : ℤ) (hw : 0 ≤ w) (hb : 0 ≤ b) (hh : b ≤ h) :
    (axisCross w b h).card = 2*w.toNat+h.toNat+1 := by
  have inter : verticalSegment w h ∩ horizontalSegment b (2*w) = {(w,b)} := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_singleton, mem_vertical, mem_horizontal]
    constructor
    · exact fun hp => Prod.ext hp.1.1 hp.2.1
    · rintro rfl
      exact ⟨⟨rfl,hb,hh⟩,⟨rfl,hw,by dsimp; omega⟩⟩
  have hcard := Finset.card_union_add_card_inter (verticalSegment w h) (horizontalSegment b (2*w))
  rw [inter, Finset.card_singleton, horizontal_card _ _ (by omega),
    vertical_card _ _ (by omega)] at hcard
  change (axisCross w b h).card + 1 = _ at hcard
  omega

theorem line_reachable {s : Shape37} (f : ℤ → Cell37) (h : ℤ)
    (mem : ∀ i, 0 ≤ i → i ≤ h → f i ∈ s)
    (adj : ∀ i, latticeAdj (f i) (f (i+1)))
    {x y : ℤ} (hx : 0 ≤ x) (hxh : x ≤ h) (hy : 0 ≤ y) (hyh : y ≤ h) :
    (cellGraph s).Reachable ⟨f x, mem x hx hxh⟩ ⟨f y, mem y hy hyh⟩ := by
  have sweep (i : ℕ) (hi : (i : ℤ) ≤ h) :
      (cellGraph s).Reachable ⟨f 0,mem 0 (by omega) (by omega)⟩
        ⟨f i,mem i (by omega) hi⟩ := by
    induction i with
    | zero => exact Reachable.rfl
    | succ i ih =>
      refine (ih (by omega)).trans (Adj.reachable ?_)
      change latticeAdj (f i) (f (i+1 : ℕ))
      simpa using adj i
  have toBase (i : ℤ) (hi : 0 ≤ i) (hih : i ≤ h) :
      (cellGraph s).Reachable ⟨f 0,mem 0 (by omega) (by omega)⟩ ⟨f i,mem i hi hih⟩ := by
    have he : (i.toNat : ℤ) = i := by omega
    convert sweep i.toNat (by omega) using 1
    exact Subtype.ext (congrArg f he.symm)
  exact (toBase x hx hxh).symm.trans (toBase y hy hyh)

private theorem cross_connected (w b h : ℤ) (hw : 0 ≤ w) (hb : 0 ≤ b) (hh : b ≤ h) :
    (cellGraph (axisCross w b h)).Connected := by
  let s := axisCross w b h
  have hc : (w,b) ∈ s := Finset.mem_union_left _
    ((mem_vertical _ _ _).mpr ⟨rfl,hb,hh⟩)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨(w,b),hc⟩,fun p => ?_⟩
  rcases Finset.mem_union.mp p.2 with hp | hp
  · obtain ⟨e,hl,hr⟩ := (mem_vertical _ _ _).mp hp
    have path := line_reachable (s := s) (fun t => (w,t)) h
      (fun t ht₁ ht₂ => Finset.mem_union_left _ ((mem_vertical _ _ _).mpr ⟨rfl,ht₁,ht₂⟩))
      (fun t => Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) hb hh hl hr
    convert path using 1
    exact Subtype.ext (Prod.ext e rfl)
  · obtain ⟨e,hl,hr⟩ := (mem_horizontal _ _ _).mp hp
    have path := line_reachable (s := s) (fun t => (t,b)) (2*w)
      (fun t ht₁ ht₂ => Finset.mem_union_right _ ((mem_horizontal _ _ _).mpr ⟨rfl,ht₁,ht₂⟩))
      (fun t => Or.inl ⟨rfl,rfl⟩) hw (by omega) hl hr
    convert path using 1
    exact Subtype.ext (Prod.ext rfl e)

private theorem cross_tree (w b h : ℤ) (hb : 0 ≤ b) (hh : b ≤ h) : tree37 (axisCross w b h) := by
  have mem (p : Cell37) : p ∈ axisCross w b h ↔
      (p.1 = w ∧ 0 ≤ p.2 ∧ p.2 ≤ h) ∨ (p.2 = b ∧ 0 ≤ p.1 ∧ p.1 ≤ 2*w) := by
    simp only [axisCross,Finset.mem_union,mem_horizontal,mem_vertical]
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq he hlt
    rw [mem] at hp hq ⊢
    dsimp
    omega
  · intro p hp q hq he hlt
    rw [mem] at hp hq ⊢
    dsimp
    omega
  · intro p hp hE hN hNE
    rw [mem] at hp hE hN hNE
    dsimp at *
    omega

private theorem vertical_as_cross (h : ℤ) (hh : 0 ≤ h) :
    verticalSegment 0 h = axisCross 0 0 h := by
  apply (Finset.union_eq_left.mpr _).symm
  intro p hp
  obtain ⟨h₁,h₂,h₃⟩ := (mem_horizontal _ _ _).mp hp
  exact (mem_vertical _ _ _).mpr ⟨by omega,by omega,by omega⟩

private theorem horizontal_connected (d : ℤ) (hd : 0 ≤ d) :
    (cellGraph (horizontalSegment 0 d)).Connected := by
  let s := horizontalSegment 0 d
  have root : (0,0) ∈ s := (mem_horizontal _ _ _).mpr ⟨rfl, by omega, hd⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨(0,0),root⟩,fun p => ?_⟩
  obtain ⟨eq,hl,hr⟩ := (mem_horizontal _ _ _).mp p.2
  have path := line_reachable (s := s) (fun t => (t,0)) d
    (fun t hl hr => (mem_horizontal _ _ _).mpr ⟨rfl,hl,hr⟩)
    (fun t => Or.inl ⟨rfl,rfl⟩) (show (0 : ℤ) ≤ 0 from le_rfl) hd hl hr
  convert path using 1
  exact Subtype.ext (Prod.ext rfl eq)

private theorem horizontal_tree (d : ℤ) : tree37 (horizontalSegment 0 d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq eq hlt
    rw [mem_horizontal] at hp hq
    omega
  · intro p hp q hq eq hlt
    rw [mem_horizontal] at hp hq ⊢
    dsimp
    omega
  · intro p hp hE hN
    rw [mem_horizontal] at hp hN
    dsimp at hN
    omega

theorem normalized_of_zero_bounds {s : Shape37}
    (x0 : ∃ p ∈ s, p.1 = 0) (y0 : ∃ p ∈ s, p.2 = 0)
    (above : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) : norm37 s = s := by
  have hn : s.Nonempty := ⟨x0.choose,x0.choose_spec.1⟩
  have hz (f : Cell37 → ℤ) (h0 : ∃ p ∈ s, f p = 0)
      (hbound : ∀ p ∈ s, 0 ≤ f p) : low37 f s = 0 := by
    unfold low37
    rw [dite_eq_left hn]
    obtain ⟨p,hp,he⟩ := h0
    obtain ⟨q,hq,hqe⟩ := Finset.mem_image.mp
      (Finset.min'_mem (s.image f) (hn.image f))
    exact le_antisymm (he ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp))
      (hqe ▸ hbound q hq)
  have eq : offset37 s = (0,0) := by
    simp [offset37, hz _ x0 (fun p hp => (above p hp).1), hz _ y0 (fun p hp => (above p hp).2)]
  unfold norm37
  rw [eq]
  have hid : move37 (0,0) = id := by funext p; simp [move37]
  simp [translate37, hid]

private theorem cross_norm (w b h : ℤ) (hw : 0 ≤ w) (hb : 0 ≤ b) (hh : b ≤ h) :
    norm37 (axisCross w b h) = axisCross w b h := by
  apply normalized_of_zero_bounds
  · exact ⟨(0,b), Finset.mem_union_right _ ((mem_horizontal _ _ _).mpr ⟨rfl, le_rfl, by omega⟩), rfl⟩
  · exact ⟨(w,0), Finset.mem_union_left _ ((mem_vertical _ _ _).mpr ⟨rfl,le_rfl,by omega⟩), rfl⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have h := (mem_vertical _ _ _).mp hp
      omega
    · have h := (mem_horizontal _ _ _).mp hp
      omega

private theorem horizontal_norm (d : ℤ) (hd : 0 ≤ d) :
    norm37 (horizontalSegment 0 d) = horizontalSegment 0 d := by
  have h : (0,0) ∈ horizontalSegment 0 d := (mem_horizontal _ _ _).mpr ⟨rfl, le_rfl, hd⟩
  apply normalized_of_zero_bounds ⟨(0,0),h,rfl⟩ ⟨(0,0),h,rfl⟩
  intro p hp
  have hm := (mem_horizontal _ _ _).mp hp
  omega

private theorem cross_reflect (w b h : ℤ) (p : Cell37) (hp : p ∈ axisCross w b h) :
    (2*w-p.1,p.2) ∈ axisCross w b h := by
  rcases Finset.mem_union.mp hp with hp | hp
  · obtain ⟨e,hl,hr⟩ := (mem_vertical _ _ _).mp hp
    exact Finset.mem_union_left _ ((mem_vertical _ _ _).mpr ⟨by dsimp; omega,hl,hr⟩)
  · obtain ⟨e,hl,hr⟩ := (mem_horizontal _ _ _).mp hp
    exact Finset.mem_union_right _ ((mem_horizontal _ _ _).mpr ⟨e,by dsimp; omega,by dsimp; omega⟩)

private theorem horizontal_reflect (d : ℤ) (p : Cell37) (hp : p ∈ horizontalSegment 0 d) :
    (d-p.1,p.2) ∈ horizontalSegment 0 d := by
  obtain ⟨e,hl,hr⟩ := (mem_horizontal _ _ _).mp hp
  exact (mem_horizontal _ _ _).mpr ⟨e,by dsimp; omega,by dsimp; omega⟩

private noncomputable def axisFixed (k : ℕ) (s : Shape37) (d : ℤ)
    (hcard : s.card = k+1) (hconn : (cellGraph s).Connected) (htree : tree37 s)
    (hnorm : norm37 s = s) (hr : ∀ p ∈ s, (d-p.1,p.2) ∈ s) :
    ↥(fixedBy (Eligible k) (sr 0 : DihedralGroup 4)) := by
  classical
  let a : Eligible k := ⟨s, (mem_eligible_iff k s).mpr ⟨hcard,hconn,htree,hnorm⟩⟩
  refine ⟨a, show (sr 0 : DihedralGroup 4) • a = a from Subtype.ext ?_⟩
  change norm37 (symShape (sr 0) s) = s
  have him : translate37 (d,0) (symShape (sr 0) s) = s := by
    change translate37 (d,0) (s.image reflect37) = s
    rw [translate37, Finset.image_image]
    ext p
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      have e : move37 (d,0) (reflect37 q) = (d-q.1,q.2) := by
        ext <;> simp [move37, reflect37, sub_eq_add_neg, add_comm]
      rw [Function.comp_apply, e]
      exact hr q hq
    · intro hp
      refine Finset.mem_image.mpr ⟨(d-p.1,p.2),hr p hp,?_⟩
      ext <;> simp [move37, reflect37]
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  have hsym : (symShape (sr 0) s).Nonempty := hn.image _
  rw [← norm_translate (d,0) hsym, him, hnorm]

private abbrev AxisFixed (k : ℕ) := ↥(fixedBy (Eligible k) (sr 0 : DihedralGroup 4))

private abbrev AxisCode (k : ℕ) :=
  Fin (1 + k % 2) ⊕ (Σ a : Fin (k/2), Fin (k-2*(a.val+1)+1))

private noncomputable def verticalFixed (k : ℕ) : AxisFixed k := by
  have eq := vertical_as_cross (k : ℤ) (by omega)
  refine axisFixed k (verticalSegment 0 k) 0 (by simpa using vertical_card 0 k (by omega)) ?_ ?_ ?_ ?_
  · rw [eq]
    exact cross_connected 0 0 k (by omega) (by omega) (by omega)
  · rw [eq]
    exact cross_tree 0 0 k (by omega) (by omega)
  · rw [eq]
    exact cross_norm 0 0 k (by omega) (by omega) (by omega)
  · intro p hp
    rw [eq] at hp ⊢
    simpa only [mul_zero] using cross_reflect 0 0 k p hp

private noncomputable def horizontalFixed (k : ℕ) : AxisFixed k :=
  axisFixed k (horizontalSegment 0 k) k
    (by simpa using horizontal_card 0 k (by omega)) (horizontal_connected k (by omega))
    (horizontal_tree k) (horizontal_norm k (by omega)) (horizontal_reflect k)

private noncomputable def crossFixed (k : ℕ) (i : Fin (k/2))
    (b : Fin (k-2*(i.val+1)+1)) : AxisFixed k := by
  let w : ℤ := (i.val+1 : ℕ)
  let h : ℤ := (k-2*(i.val+1) : ℕ)
  have hw : 0 ≤ w := by dsimp [w]; omega
  have hb : (0 : ℤ) ≤ b.val := by omega
  have hh : (b.val : ℤ) ≤ h := by dsimp [h]; exact_mod_cast (Nat.lt_succ_iff.mp b.isLt)
  have hsize : 2 * w.toNat + h.toNat + 1 = k+1 := by
    have hi := i.isLt
    dsimp [w, h]
    omega
  exact axisFixed k (axisCross w b.val h) (2*w)
    ((cross_card _ _ _ hw hb hh).trans hsize) (cross_connected _ _ _ hw hb hh)
    (cross_tree _ _ _ hb hh) (cross_norm _ _ _ hw hb hh) (cross_reflect _ _ _)

private noncomputable def decodeAxis (k : ℕ) : AxisCode k → AxisFixed k
  | Sum.inl i => if i.val = 0 then verticalFixed k else horizontalFixed k
  | Sum.inr ⟨a,b⟩ => crossFixed k a b

private theorem decodeAxis_surjective (k : ℕ) : Function.Surjective (decodeAxis k) := by
  classical
  intro a
  let s : Shape37 := a.1.1
  have hs : s ∈ eligibleShapes k := a.1.2
  have hsize := (fixed_shape (Finset.mem_filter.mp hs).1).1
  change s.card = k+1 at hsize
  rcases axis_support_model a with ⟨h,hh,he⟩ | ⟨d,hd,hparity,he⟩ | ⟨w,b,h,hw,hb,hh,he⟩
  · have eq : s = verticalSegment 0 h := Finset.ext (fun p => (he p).trans (mem_vertical _ _ _).symm)
    rw [eq, vertical_card _ _ hh] at hsize
    have hk : h = k := by omega
    refine ⟨Sum.inl ⟨0,by omega⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (if (0 : ℕ) = 0 then verticalSegment 0 k else horizontalSegment 0 k) = s
    rw [ite_eq_left rfl, eq, hk]
  · have eq : s = horizontalSegment 0 d := Finset.ext (fun p => (he p).trans (mem_horizontal _ _ _).symm)
    rw [eq, horizontal_card _ _ hd] at hsize
    have hk : d = k := by omega
    have hi : 1 < 1 + k % 2 := by omega
    refine ⟨Sum.inl ⟨1,hi⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change (if (1 : ℕ) = 0 then verticalSegment 0 k else horizontalSegment 0 k) = s
    rw [ite_eq_right (by decide), eq, hk]
  · have eq : s = axisCross w b h := by
      ext p
      rw [he p]
      simp only [axisCross,Finset.mem_union,mem_horizontal,mem_vertical]
    rw [eq, cross_card _ _ _ (by omega) hb hh] at hsize
    have hw' : 2*w.toNat ≤ k := by omega
    let i : Fin (k/2) := ⟨w.toNat-1,by omega⟩
    have hi : (i.val+1 : ℕ) = w.toNat := by dsimp [i]; omega
    have hlen : k-2*(i.val+1) = h.toNat := by omega
    let j : Fin (k-2*(i.val+1)+1) := ⟨b.toNat,by omega⟩
    refine ⟨Sum.inr ⟨i,j⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    change axisCross (i.val+1 : ℕ) j.val ((k-2*(i.val+1) : ℕ) : ℤ) = s
    rw [eq]
    congr 1
    · omega
    · exact Int.toNat_of_nonneg hb
    · omega

private def axisWidth (k : ℕ) : AxisCode k → ℕ
  | Sum.inl i => if i.val = 0 then 0 else k
  | Sum.inr ⟨a,_⟩ => 2*(a.val+1)

private theorem decodeAxis_width (k : ℕ) (x : AxisCode k) :
    let s := (decodeAxis k x).1.1
    (∃ p ∈ s, p.1 = axisWidth k x) ∧ ∀ p ∈ s, p.1 ≤ axisWidth k x := by
  cases x with
  | inl i =>
    by_cases hi : i.val = 0
    · simp only [decodeAxis, axisWidth, hi, ite_eq_left]
      change (∃ p ∈ verticalSegment 0 k, p.1 = 0) ∧ ∀ p ∈ verticalSegment 0 k, p.1 ≤ 0
      exact ⟨⟨(0,0),(mem_vertical _ _ _).mpr ⟨rfl,le_rfl,by omega⟩,rfl⟩,
        fun p hp => le_of_eq ((mem_vertical _ _ _).mp hp).1⟩
    · simp only [decodeAxis, axisWidth, hi]
      change (∃ p ∈ horizontalSegment 0 k, p.1 = k) ∧ ∀ p ∈ horizontalSegment 0 k, p.1 ≤ k
      exact ⟨⟨(k,0),(mem_horizontal _ _ _).mpr ⟨rfl,by omega,le_rfl⟩,rfl⟩,
        fun p hp => ((mem_horizontal _ _ _).mp hp).2.2⟩
  | inr x =>
    obtain ⟨i,b⟩ := x
    let w : ℤ := (i.val+1 : ℕ)
    let h : ℤ := ((k-2*(i.val+1) : ℕ) : ℤ)
    have hw : (2*(i.val+1) : ℕ) = 2*w := by simp [w]
    change (∃ p ∈ axisCross w b.val h, p.1 = (2*(i.val+1) : ℕ)) ∧
      ∀ p ∈ axisCross w b.val h, p.1 ≤ (2*(i.val+1) : ℕ)
    rw [hw]
    refine ⟨⟨(2*w,b.val),Finset.mem_union_right _ ((mem_horizontal _ _ _).mpr
      ⟨rfl,by dsimp [w]; omega,le_rfl⟩),rfl⟩,?_⟩
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · have ex := (mem_vertical _ _ _).mp hp
      dsimp [w] at *
      omega
    · exact ((mem_horizontal _ _ _).mp hp).2.2

private theorem inl_width_cases (k : ℕ) (i : Fin (1+k%2)) :
    axisWidth k (Sum.inl i) = 0 ∨ axisWidth k (Sum.inl i) % 2 = 1 := by
  have hi := i.isLt
  by_cases iz : i.val = 0
  · simp [axisWidth, iz]
  · right
    rw [axisWidth, ite_eq_right iz]
    omega

private theorem decodeAxis_injective (k : ℕ) : Function.Injective (decodeAxis k) := by
  intro x y e
  have es : (decodeAxis k x).1.1 = (decodeAxis k y).1.1 :=
    congrArg (fun a : AxisFixed k => a.1.1) e
  obtain ⟨⟨p,hp,ep⟩,hx⟩ := decodeAxis_width k x
  obtain ⟨⟨q,hq,eq⟩,hy⟩ := decodeAxis_width k y
  have ex := hx q (es.symm ▸ hq)
  have ey := hy p (es ▸ hp)
  have ew : axisWidth k x = axisWidth k y := by omega
  cases x with
  | inl i =>
    cases y with
    | inl j =>
      have hi := i.isLt
      have hj := j.isLt
      apply congrArg Sum.inl
      apply Fin.ext
      by_cases iz : i.val = 0 <;> by_cases jz : j.val = 0 <;>
        simp [axisWidth, iz, jz] at ew <;> omega
    | inr y =>
      obtain ⟨j,c⟩ := y
      have h := inl_width_cases k i
      change axisWidth k (Sum.inl i) = 2*(j.val+1) at ew
      omega
  | inr x =>
    cases y with
    | inl j =>
      obtain ⟨i,b⟩ := x
      have h := inl_width_cases k j
      change 2*(i.val+1) = axisWidth k (Sum.inl j) at ew
      omega
    | inr y =>
      obtain ⟨i,b⟩ := x
      obtain ⟨j,c⟩ := y
      change 2*(i.val+1) = 2*(j.val+1) at ew
      have eij : i = j := Fin.ext (by omega)
      subst j
      let w : ℤ := (i.val+1 : ℕ)
      let h : ℤ := ((k-2*(i.val+1) : ℕ) : ℤ)
      change axisCross w b.val h = axisCross w c.val h at es
      have hm : (2*w,(b.val : ℤ)) ∈ axisCross w b.val h := Finset.mem_union_right _
        ((mem_horizontal _ _ _).mpr ⟨rfl,by dsimp [w]; omega,le_rfl⟩)
      rw [es] at hm
      have eb : b = c := by
        apply Fin.ext
        rcases Finset.mem_union.mp hm with hm | hm
        · have h := ((mem_vertical _ _ _).mp hm).1
          dsimp [w] at h
          omega
        · have he : (b.val : ℤ) = c.val := ((mem_horizontal _ _ _).mp hm).1
          exact_mod_cast he
      subst c
      rfl

private theorem axis_code_card_eq (k : ℕ) :
    Nat.card (AxisCode k) = 1 + k % 2 + ∑ a : Fin (k/2), (k-2*(a.val+1)+1) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
  simp

private theorem axis_card_sum (k : ℕ) :
    ((1 + k % 2 + ∑ a : Fin (k/2), (k-2*(a.val+1)+1) : ℕ) : ℤ) = axis k := by
  let m := k / 2
  change ((1 + k % 2 + ∑ a : Fin m, (k-2*(a.val+1)+1) : ℕ) : ℤ) = axis k
  push_cast
  have sumEq :
      (∑ a : Fin m, (((k-2*(a.val+1) : ℕ) : ℤ) + 1)) =
        ∑ a : Fin m, ((k : ℤ) - 2 * (a.val+1) + 1) := by
    apply Finset.sum_congr rfl
    intro a ha
    have hb := a.isLt
    have le : 2*(a.val+1) ≤ k := by dsimp [m] at hb; omega
    push_cast [Nat.cast_sub le]
    ring
  rw [sumEq]
  have hsum (n : ℕ) :
      (∑ a : Fin n, ((k : ℤ) - 2 * (a.val+1) + 1)) =
        (n : ℤ) * (k - n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
      rw [ih]
      ring
  rw [hsum]
  have hm : (k : ℤ) = 2*(m : ℤ) + ((k % 2 : ℕ) : ℤ) := by dsimp [m]; omega
  unfold axis
  change 1 + ((k%2 : ℕ) : ℤ) + (m : ℤ) * ((k : ℤ) - m) =
    if k % 2 = 0 then (m : ℤ)^2+1 else (m : ℤ)*((m : ℤ)+1)+2
  have hr : k % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases hk : k % 2 <;> simp at hm ⊢ <;> rw [hm] <;> ring

/-- The number of shapes fixed by an axis reflection agrees with the axis term
in the Burnside calculation. -/
theorem axis_fixed_count (k : ℕ) :
    (fixedCount k (sr 0) : ℤ) = axis k := by
  change (Nat.card (AxisFixed k) : ℤ) = axis k
  have eq := Nat.card_congr (Equiv.ofBijective (decodeAxis k)
    ⟨decodeAxis_injective k, decodeAxis_surjective k⟩)
  rw [← eq, axis_code_card_eq]
  exact axis_card_sum k

end PolyominoCount
