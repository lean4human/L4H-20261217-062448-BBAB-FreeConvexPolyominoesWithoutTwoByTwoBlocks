import QuarterTurnGeometry

namespace PolyominoCount

open DihedralGroup SimpleGraph MulAction

def halfAbout (d p : Cell37) : Cell37 := (d.1-p.1,d.2-p.2)

theorem half_involutive (d : Cell37) : Function.Involutive (halfAbout d) := by
  intro p
  ext <;> dsimp [halfAbout] <;> omega

private theorem half_adj (d p q : Cell37) :
    latticeAdj (halfAbout d p) (halfAbout d q) ↔ latticeAdj p q := by
  simp only [halfAbout,latticeAdj]
  constructor <;> intro h <;> rcases h with h | h | h | h <;> omega

private def halfIso (s : Shape37) (d : Cell37) (hs : ∀ p ∈ s, halfAbout d p ∈ s) :
    cellGraph s ≃g cellGraph s where
  toFun p := ⟨halfAbout d p.1,hs _ p.2⟩
  invFun p := ⟨halfAbout d p.1,hs _ p.2⟩
  left_inv p := Subtype.ext (half_involutive d p.1)
  right_inv p := Subtype.ext (half_involutive d p.1)
  map_rel_iff' := half_adj d _ _

private theorem half_lift {k : ℕ} (a : ↥(fixedBy (Eligible k) (r 2 : DihedralGroup 4))) :
    ∃ d : Cell37, ∀ p ∈ a.1.1, halfAbout d p ∈ a.1.1 := by
  let s := a.1.1
  let d := offset37 (symShape (r 2) s)
  have hfix : (r 2 : DihedralGroup 4) • a.1 = a.1 := a.2
  have hs : norm37 (symShape (r 2) s) = s := congrArg Subtype.val hfix
  have im : s.image (halfAbout d) = s := by
    calc
      s.image (halfAbout d) = translate37 d (symShape (r 2) s) := ?_
      _ = s := hs
    unfold translate37 symShape
    rw [Finset.image_image]
    congr 1
    funext p
    change (d.1-p.1,d.2-p.2) = (-p.1+d.1,-p.2+d.2)
    ext <;> omega
  refine ⟨d,fun p hp => ?_⟩
  have h := Finset.mem_image_of_mem (halfAbout d) (show p ∈ s from hp)
  rwa [im] at h

private theorem half_swap_midpoint (d p q : Cell37) (h : halfAbout d p = q) :
    d = (p.1+q.1,p.2+q.2) := by
  have x := congrArg Prod.fst h
  have y := congrArg Prod.snd h
  dsimp [halfAbout] at x y
  exact Prod.ext (by dsimp; omega) (by dsimp; omega)

def CellCenteredHalf (s : Shape37) : Prop :=
  ∃ c ∈ s, ∀ p ∈ s, halfAbout (2*c.1,2*c.2) p ∈ s

def HorizontallyCenteredHalf (s : Shape37) : Prop :=
  ∃ c ∈ s, (c.1+1,c.2) ∈ s ∧ ∀ p ∈ s, halfAbout (2*c.1+1,2*c.2) p ∈ s

def VerticallyCenteredHalf (s : Shape37) : Prop :=
  ∃ c ∈ s, (c.1,c.2+1) ∈ s ∧ ∀ p ∈ s, halfAbout (2*c.1,2*c.2+1) p ∈ s

theorem half_center_classification {k : ℕ}
    (a : ↥(fixedBy (Eligible k) (r 2 : DihedralGroup 4))) :
    CellCenteredHalf a.1.1 ∨ HorizontallyCenteredHalf a.1.1 ∨ VerticallyCenteredHalf a.1.1 := by
  classical
  let s := a.1.1
  have hs : s ∈ eligibleShapes k := a.1.2
  obtain ⟨hf,ht⟩ := Finset.mem_filter.mp hs
  have tree := fixed_shape_isTree hf ht
  obtain ⟨d,hd⟩ := half_lift a
  let f := halfIso s d hd
  rcases tree_iso_fixed_vertex_or_edge tree f with ⟨c,hc⟩ | ⟨u,v,edge,hu,hv⟩
  · have h := half_swap_midpoint d c.1 c.1 (congrArg Subtype.val hc)
    have e : d = (2*c.1.1,2*c.1.2) := h.trans
      (Prod.ext (by dsimp; omega) (by dsimp; omega))
    exact Or.inl ⟨c.1,c.2,e ▸ hd⟩
  · have hx := half_swap_midpoint d u.1 v.1 (congrArg Subtype.val hu)
    have h : latticeAdj u.1 v.1 := edge
    rcases h with h | h | h | h
    · have e : v.1 = (u.1.1+1,u.1.2) := Prod.ext h.1 h.2
      have ed : d = (2*u.1.1+1,2*u.1.2) := hx.trans
        (Prod.ext (by dsimp; omega) (by dsimp; omega))
      exact Or.inr (Or.inl ⟨u.1,u.2,e ▸ v.2,ed ▸ hd⟩)
    · have e : u.1 = (v.1.1+1,v.1.2) := Prod.ext (by dsimp; omega) h.2.symm
      have ed : d = (2*v.1.1+1,2*v.1.2) := hx.trans
        (Prod.ext (by dsimp; omega) (by dsimp; omega))
      exact Or.inr (Or.inl ⟨v.1,v.2,e ▸ u.2,ed ▸ hd⟩)
    · have e : v.1 = (u.1.1,u.1.2+1) := Prod.ext h.1 h.2
      have ed : d = (2*u.1.1,2*u.1.2+1) := hx.trans
        (Prod.ext (by dsimp; omega) (by dsimp; omega))
      exact Or.inr (Or.inr ⟨u.1,u.2,e ▸ v.2,ed ▸ hd⟩)
    · have e : u.1 = (v.1.1,v.1.2+1) := Prod.ext h.1.symm (by dsimp; omega)
      have ed : d = (2*v.1.1,2*v.1.2+1) := hx.trans
        (Prod.ext (by dsimp; omega) (by dsimp; omega))
      exact Or.inr (Or.inr ⟨v.1,v.2,e ▸ u.2,ed ▸ hd⟩)

/-- With a horizontal bridge at the height of the center, the cells on its
right all lie on one side of the horizontal line through the center. This
covers both centers at cells and centers inside horizontal edges. -/
theorem half_right_on_one_side {s : Shape37} (ht : tree37 s) (conn : (cellGraph s).Connected)
    (c d : Cell37) (left : c ∈ s) (right : (c.1+1,c.2) ∈ s)
    (hx : d.1 ≤ 2*c.1+1) (hy : d.2 = 2*c.2)
    (stable : ∀ p ∈ s, halfAbout d p ∈ s) :
    (∀ p ∈ s, c.1 < p.1 → c.2 ≤ p.2) ∨
      (∀ p ∈ s, c.1 < p.1 → p.2 ≤ c.2) := by
  classical
  by_cases above : ∀ p ∈ s, c.1 < p.1 → c.2 ≤ p.2
  · exact Or.inl above
  · right
    push Not at above
    obtain ⟨q,hq,hright,hbelow⟩ := above
    intro p hp hpRight
    by_contra! hhigh
    let u : ↑(s : Set Cell37) := ⟨halfAbout d q,stable _ hq⟩
    let v : ↑(s : Set Cell37) := ⟨p,hp⟩
    have hu : u.1.1 ≤ c.1 := by change d.1-q.1 ≤ c.1; omega
    have hur : c.2 < u.1.2 := by change c.2 < d.2-q.2; omega
    have h := bridge_height_between ht conn u v hu hpRight left right
    have hb := h.1
    change min u.1.2 p.2 ≤ c.2 at hb
    omega

/-- A half turn with a center in a horizontal or vertical edge partitions its
cells into pairs on opposite sides of that edge's bisector. -/
theorem half_card_of_odd_coordinate {s : Shape37} (d : Cell37) (coord : Cell37 → ℤ) (bound : ℤ)
    (hOdd : bound % 2 = 1) (coordinate : ∀ x, coord (halfAbout d x) = bound-coord x)
    (stable : ∀ p ∈ s, halfAbout d p ∈ s) :
    s.card = 2 * (s.filter (fun p => bound < 2*coord p)).card := by
  classical
  let hi := s.filter (fun p => bound < 2*coord p)
  let lo := s.filter (fun p => 2*coord p < bound)
  have e : lo.image (halfAbout d) = hi := by
    ext p
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨stable _ hs,by rw [coordinate]; omega⟩
    · intro hp
      obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_image.mpr ⟨halfAbout d p, Finset.mem_filter.mpr
        ⟨stable _ hs,by rw [coordinate]; omega⟩,half_involutive d p⟩
  have cover : hi ∪ lo = s := by
    ext p
    simp only [hi,lo,Finset.mem_union,Finset.mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hp
      by_cases h : bound < 2*coord p
      · exact Or.inl ⟨hp,h⟩
      · exact Or.inr ⟨hp,by omega⟩
  have hd : Disjoint hi lo := by
    apply Finset.disjoint_left.mpr
    intro p h k
    exact (not_lt_of_gt (Finset.mem_filter.mp h).2) (Finset.mem_filter.mp k).2
  have half : hi.card = lo.card := by rw [← e,Finset.card_image_of_injective _ (half_involutive d).injective]
  change s.card = 2 * hi.card
  rw [← cover,Finset.card_union_of_disjoint hd]
  omega

/-- A cell-centered half turn has one central cell and pairs of cells on
opposite sides in lexicographic order. -/
theorem half_card_of_cell_center {s : Shape37} {c : Cell37} (hc : c ∈ s)
    (stable : ∀ p ∈ s, halfAbout (2*c.1,2*c.2) p ∈ s) :
    s.card % 2 = 1 := by
  let d : Cell37 := (2*c.1,2*c.2)
  let below (p : Cell37) : Prop := p.1 < c.1 ∨ p.1 = c.1 ∧ p.2 < c.2
  let above (p : Cell37) : Prop := c.1 < p.1 ∨ p.1 = c.1 ∧ c.2 < p.2
  let hi := s.filter above
  let lo := s.filter below
  have e : lo.image (halfAbout d) = hi := by
    ext p
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨stable _ hs,?_⟩
      dsimp [d,above,below,halfAbout] at *
      omega
    · intro hp
      obtain ⟨hs,hx⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_image.mpr ⟨halfAbout d p,Finset.mem_filter.mpr ⟨stable _ hs,?_⟩,
        half_involutive d p⟩
      dsimp [d,above,below,halfAbout] at *
      omega
  have cover : insert c (hi ∪ lo) = s := by
    ext p
    simp only [hi,lo,Finset.mem_insert,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hp,_⟩ | ⟨hp,_⟩) <;> assumption
    · intro hp
      by_cases he : p = c
      · exact Or.inl he
      · have coefficients : p.1 ≠ c.1 ∨ p.2 ≠ c.2 := by
          by_contra! heq
          exact he (Prod.ext heq.1 heq.2)
        by_cases h : above p
        · exact Or.inr (Or.inl ⟨hp,h⟩)
        · refine Or.inr (Or.inr ⟨hp,?_⟩)
          dsimp [above,below] at *
          omega
  have hd : Disjoint hi lo := by
    apply Finset.disjoint_left.mpr
    intro p h k
    have ha := (Finset.mem_filter.mp h).2
    have hb := (Finset.mem_filter.mp k).2
    dsimp [above,below] at ha hb
    omega
  have fresh : c ∉ hi ∪ lo := by simp [hi,lo,above,below]
  have same : hi.card = lo.card := by rw [← e,Finset.card_image_of_injective _ (half_involutive d).injective]
  rw [← cover,Finset.card_insert_of_notMem fresh,Finset.card_union_of_disjoint hd]
  omega

theorem half_center_of_odd_size {k : ℕ} (h : k % 2 = 0)
    (a : ↥(fixedBy (Eligible k) (r 2 : DihedralGroup 4))) : CellCenteredHalf a.1.1 := by
  classical
  have ha : a.1.1 ∈ eligibleShapes k := a.1.2
  have hn := (fixed_shape (Finset.mem_filter.mp ha).1).1
  rcases half_center_classification a with hd | ⟨c,hc,he,hstable⟩ | ⟨c,hc,he,hstable⟩
  · exact hd
  · have he := half_card_of_odd_coordinate (2*c.1+1,2*c.2) Prod.fst (2*c.1+1)
      (by omega) (fun _ => rfl) hstable
    omega
  · have he := half_card_of_odd_coordinate (2*c.1,2*c.2+1) Prod.snd (2*c.2+1)
      (by omega) (fun _ => rfl) hstable
    omega

theorem half_center_of_even_size {k : ℕ} (h : k % 2 ≠ 0)
    (a : ↥(fixedBy (Eligible k) (r 2 : DihedralGroup 4))) :
    HorizontallyCenteredHalf a.1.1 ∨ VerticallyCenteredHalf a.1.1 := by
  classical
  have ha : a.1.1 ∈ eligibleShapes k := a.1.2
  have hn := (fixed_shape (Finset.mem_filter.mp ha).1).1
  rcases half_center_classification a with ⟨c,hc,hs⟩ | hd
  · have odd := half_card_of_cell_center hc hs
    omega
  · exact hd

end PolyominoCount
