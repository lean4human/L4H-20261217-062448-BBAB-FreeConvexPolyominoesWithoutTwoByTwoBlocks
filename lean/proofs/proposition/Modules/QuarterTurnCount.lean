import QuarterTurnGeometry
import Mathlib.Data.Int.Interval

namespace PolyominoCount

open SimpleGraph DihedralGroup MulAction

private def cross (c : Cell37) (m : ℕ) : Shape37 :=
  let radius := Finset.Icc (-(m : ℤ)) m
  radius.image (fun t => (c.1 + t, c.2)) ∪ radius.image (fun t => (c.1, c.2 + t))

private theorem mem_cross (c p : Cell37) (m : ℕ) :
    p ∈ cross c m ↔ (p.2 = c.2 ∧ c.1 - m ≤ p.1 ∧ p.1 ≤ c.1 + m) ∨
      (p.1 = c.1 ∧ c.2 - m ≤ p.2 ∧ p.2 ≤ c.2 + m) := by
  simp only [cross, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · left
      dsimp
      omega
    · right
      dsimp
      omega
  · rintro (⟨h,hl,hr⟩ | ⟨h,hl,hr⟩)
    · exact Or.inl ⟨p.1-c.1, ⟨by omega, by omega⟩, Prod.ext (by dsimp; omega) h.symm⟩
    · exact Or.inr ⟨p.2-c.2, ⟨by omega, by omega⟩, Prod.ext h.symm (by dsimp; omega)⟩

private theorem cross_card (c : Cell37) (m : ℕ) : (cross c m).card = 4*m+1 := by
  let i := Finset.Icc (-(m : ℤ)) m
  let a : Finset Cell37 := i.image (fun t => (c.1+t,c.2))
  let b : Finset Cell37 := i.image (fun t => (c.1,c.2+t))
  have inter : a ∩ b = {c} := by
    ext p
    simp only [a, b, i, Finset.mem_inter, Finset.mem_image, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨x, _, hx⟩, ⟨y, _, hy⟩⟩
      exact Prod.ext (congrArg Prod.fst hy).symm (congrArg Prod.snd hx).symm
    · rintro rfl
      exact ⟨⟨0, ⟨by omega, by omega⟩, by simp⟩,
        ⟨0, ⟨by omega, by omega⟩, by simp⟩⟩
  have ha : a.card = i.card := Finset.card_image_of_injective _ (fun x y h => by
    have hx := congrArg Prod.fst h
    dsimp at hx
    omega)
  have hb : b.card = i.card := Finset.card_image_of_injective _ (fun x y h => by
    have hy := congrArg Prod.snd h
    dsimp at hy
    omega)
  have hi : i.card = 2*m+1 := by
    dsimp [i]
    rw [Int.card_Icc]
    omega
  have h := Finset.card_union_add_card_inter a b
  rw [inter, ha, hb, hi, Finset.card_singleton] at h
  change (a ∪ b).card = 4*m+1
  omega

private def rotateAt (c p : Cell37) : Cell37 := (c.1 + c.2 - p.2, c.2 - c.1 + p.1)

private theorem quarter_classification {k : ℕ}
    (a : ↥(fixedBy (Eligible k) (r 1 : DihedralGroup 4))) :
    ∃ c : Cell37, a.1.1 = cross c (k/4) ∧ k % 4 = 0 := by
  classical
  let s : Shape37 := a.1.1
  obtain ⟨c,hc,haxes,hsym⟩ := quarter_on_axes a
  have hs : s ∈ eligibleShapes k := a.1.2
  obtain ⟨hfix, htree⟩ := Finset.mem_filter.mp hs
  have hnonempty : (s.image Prod.fst).Nonempty := ⟨c.1, Finset.mem_image_of_mem _ hc⟩
  let v := (s.image Prod.fst).max' hnonempty
  have vmax (p : Cell37) (hp : p ∈ s) : p.1 ≤ v :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  have hv : c.1 ≤ v := vmax c hc
  let m := (v-c.1).toNat
  have hm : c.1 + m = v := by dsimp [m]; omega
  have heast : (c.1 + m,c.2) ∈ s := by
    obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp
      (show v ∈ s.image Prod.fst from Finset.max'_mem _ _)
    rcases haxes p hp with h | h
    · have eq : (c.1 + m,c.2) = c := Prod.ext (by omega) rfl
      rwa [eq]
    · have eq : (c.1 + m,c.2) = p := Prod.ext (by omega) h.symm
      rwa [eq]
  have rot_mem (p : Cell37) (hp : p ∈ s) : rotateAt c p ∈ s := hsym p hp
  have hnorth : (c.1,c.2 + m) ∈ s := by
    have h := rot_mem _ heast
    rwa [show rotateAt c (c.1 + m,c.2) = (c.1,c.2 + m) from
      Prod.ext (by dsimp [rotateAt]; omega) (by dsimp [rotateAt]; omega)] at h
  have hwest : (c.1 - m,c.2) ∈ s := by
    have h := rot_mem _ hnorth
    rwa [show rotateAt c (c.1,c.2 + m) = (c.1 - m,c.2) from
      Prod.ext (by dsimp [rotateAt]; omega) (by dsimp [rotateAt]; omega)] at h
  have hsouth : (c.1,c.2 - m) ∈ s := by
    have h := rot_mem _ hwest
    rwa [show rotateAt c (c.1 - m,c.2) = (c.1,c.2 - m) from
      Prod.ext (by dsimp [rotateAt]; omega) (by dsimp [rotateAt]; omega)] at h
  have eq : s = cross c m := by
    ext p
    rw [mem_cross]
    constructor
    · intro hp
      have h0 := vmax p hp
      have hp₁ := rot_mem p hp
      have hp₂ := rot_mem _ hp₁
      have hp₃ := rot_mem _ hp₂
      have h1 := vmax _ hp₁
      have h2 := vmax _ hp₂
      have h3 := vmax _ hp₃
      dsimp [rotateAt] at h1 h2 h3
      rcases haxes p hp with h | h
      · exact Or.inr ⟨h, by omega, by omega⟩
      · exact Or.inl ⟨h, by omega, by omega⟩
    · rintro (⟨h,hl,hr⟩ | ⟨h,hl,hr⟩)
      · have hrow := row_interval htree hwest heast hl hr
        simpa only [← h, Prod.eta] using hrow
      · have hcol := col_interval htree hsouth hnorth hl hr
        simpa only [← h, Prod.eta] using hcol
  have hcard : 4*m+1 = k+1 := by rw [← cross_card c m, ← eq, (fixed_shape hfix).1]
  have hradius : m = k/4 := by omega
  exact ⟨c, hradius ▸ eq, by omega⟩

private theorem cross_tree (m : ℕ) : tree37 (cross (0,0) m) := by
  have hm (p : Cell37) :
      p ∈ cross (0,0) m ↔ (p.2 = 0 ∧ -(m : ℤ) ≤ p.1 ∧ p.1 ≤ m) ∨
        (p.1 = 0 ∧ -(m : ℤ) ≤ p.2 ∧ p.2 ≤ m) := by
    simpa using mem_cross (0,0) p m
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq he hlt
    rw [hm] at hp hq ⊢
    dsimp
    omega
  · intro p hp q hq he hlt
    rw [hm] at hp hq ⊢
    dsimp
    omega
  · intro p hp hE hN hNE
    rw [hm] at hp hE hN hNE
    dsimp at *
    omega

private theorem cross_center_mem (m : ℕ) : (0,0) ∈ cross (0,0) m :=
  (mem_cross _ _ _).mpr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩)

private theorem cross_connected (m : ℕ) : (cellGraph (cross (0,0) m)).Connected := by
  let s := cross (0,0) m
  let c : ↑(s : Set Cell37) := ⟨(0,0), cross_center_mem m⟩
  have along (f : ℤ → Cell37)
      (hmem : ∀ t, -(m : ℤ) ≤ t → t ≤ m → f t ∈ s)
      (hadj : ∀ t, latticeAdj (f t) (f (t+1)))
      (hzero : f 0 = (0,0))
      (t : ℤ) (hl : -(m : ℤ) ≤ t) (hr : t ≤ m) :
      (cellGraph s).Reachable c ⟨f t,hmem t hl hr⟩ := by
    have sweep (n : ℕ) (hn : n ≤ m) :
        (cellGraph s).Reachable c ⟨f n,hmem n (by omega) (by omega)⟩ ∧
        (cellGraph s).Reachable c ⟨f (- (n : ℤ)),hmem (- (n : ℤ)) (by omega) (by omega)⟩ := by
      induction n with
      | zero =>
        have he : ⟨f 0,hmem 0 (by omega) (by omega)⟩ = c := Subtype.ext hzero
        simp [he]
      | succ n ih =>
        have old := ih (by omega)
        constructor
        · apply old.1.trans
          apply Adj.reachable
          change latticeAdj (f n) (f (n+1 : ℕ))
          simpa using hadj n
        · apply old.2.trans
          apply Adj.reachable
          change latticeAdj (f (-(n : ℤ))) (f (-((n+1 : ℕ) : ℤ)))
          have he : -((n+1 : ℕ) : ℤ)+1 = -(n : ℤ) := by omega
          have e := hadj (-((n+1 : ℕ) : ℤ))
          rw [he] at e
          exact (show latticeGraph.Adj _ _ from e).symm
    by_cases ht : 0 ≤ t
    · have he : (t.toNat : ℤ) = t := by omega
      have h := (sweep t.toNat (by omega)).1
      convert h using 1
      exact Subtype.ext (congrArg f he.symm)
    · have he : -(((-t).toNat : ℕ) : ℤ) = t := by omega
      have h := (sweep (-t).toNat (by omega)).2
      convert h using 1
      exact Subtype.ext (congrArg f he.symm)
  refine (connected_iff_exists_forall_reachable _).mpr ⟨c, fun p => ?_⟩
  rcases (mem_cross (0,0) p.1 m).mp p.2 with ⟨e,hl,hr⟩ | ⟨e,hl,hr⟩
  · have straight := along (fun t => (t,0))
      (fun t hl hr => (mem_cross _ _ _).mpr (Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
      (fun t => Or.inl ⟨rfl,rfl⟩) rfl p.1.1 (by simpa using hl) (by simpa using hr)
    convert straight using 1
    exact Subtype.ext (Prod.ext rfl e)
  · have straight := along (fun t => (0,t))
      (fun t hl hr => (mem_cross _ _ _).mpr (Or.inr ⟨rfl, by dsimp; omega, by dsimp; omega⟩))
      (fun t => Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) rfl p.1.2 (by simpa using hl) (by simpa using hr)
    convert straight using 1
    exact Subtype.ext (Prod.ext e rfl)

private theorem cross_translate (c : Cell37) (m : ℕ) :
    cross c m = translate37 c (cross (0,0) m) := by
  dsimp [cross, translate37]
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1
  all_goals
    congr 1
    funext t
    ext <;> simp [move37, add_comm]

private theorem cross_rot (m : ℕ) : symShape (r 1) (cross (0,0) m) = cross (0,0) m := by
  ext p
  change (p ∈ (cross (0,0) m).image turn37) ↔ p ∈ cross (0,0) m
  simp only [Finset.mem_image, mem_cross]
  constructor
  · rintro ⟨q, hq, rfl⟩
    dsimp [turn37] at *
    omega
  · intro hp
    refine ⟨(p.2,-p.1), ?_, ?_⟩
    · dsimp at *
      omega
    · ext <;> simp [turn37]

private theorem rot_translate (d : Cell37) (s : Shape37) :
    symShape (r 1) (translate37 d s) = translate37 (turn37 d) (symShape (r 1) s) := by
  change (translate37 d s).image turn37 = translate37 (turn37 d) (s.image turn37)
  simp only [translate37, Finset.image_image]
  congr 1
  funext p
  ext <;> simp [move37, turn37, add_comm]

/-- There is one quarter-turn-invariant translation class at size `k+1` if
`4 ∣ k`, and zero otherwise. -/
theorem quarter_fixed_count (k : ℕ) :
    (fixedCount k (r 1) : ℤ) = quarter k := by
  classical
  unfold fixedCount quarter
  let X := ↥(fixedBy (Eligible k) (r 1 : DihedralGroup 4))
  change (Nat.card X : ℤ) = _
  by_cases hk : k % 4 = 0
  · rw [ite_eq_left hk]
    let m := k/4
    let s := cross (0,0) m
    let base := norm37 s
    have hn : s.Nonempty := ⟨(0,0), cross_center_mem m⟩
    have hc : s.card = k+1 := by rw [cross_card]; dsimp [m]; omega
    have tree : (cellGraph s).IsTree := ⟨cross_connected m, cellGraph_acyclic (cross_tree m)⟩
    have eligible : base ∈ eligibleShapes k :=
      Finset.mem_filter.mpr ⟨norm_mem_fixed_of_tree k hc tree, tree_translate (cross_tree m) _⟩
    let y : Eligible k := ⟨base,eligible⟩
    have hfixed : (r 1 : DihedralGroup 4) • y = y := by
      apply Subtype.ext
      change norm37 (symShape (r 1) (translate37 (offset37 s) s)) = base
      rw [rot_translate, cross_rot, norm_translate _ hn]
    let x : X := ⟨y,hfixed⟩
    have hcard : Nat.card X = 1 := Nat.card_eq_one_iff_exists.mpr ⟨x, fun a => by
      obtain ⟨c, hes, _⟩ := quarter_classification a
      have ah := fixed_shape_normalized (Finset.mem_filter.mp a.1.2).1
      apply Subtype.ext
      apply Subtype.ext
      change a.1.1 = base
      rw [← ah, hes, cross_translate, norm_translate _ hn]⟩
    rw [hcard]
    rfl
  · rw [ite_eq_right hk]
    have hempty : IsEmpty X := ⟨fun a => hk (quarter_classification a).choose_spec.2⟩
    rw [show Nat.card X = 0 from Nat.card_eq_zero.mpr (Or.inl hempty)]
    rfl

end PolyominoCount
