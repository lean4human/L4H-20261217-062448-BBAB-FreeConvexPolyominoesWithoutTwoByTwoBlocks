import TreeFixedPoint
import PolyominoFixedCounts
import PathGeometry

namespace PolyominoCount

open SimpleGraph DihedralGroup MulAction

private def affineQuarter (d p : Cell37) : Cell37 :=
  (d.1 - p.2, d.2 + p.1)

private theorem affineQuarter_injective (d : Cell37) : Function.Injective (affineQuarter d) := by
  intro p q h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  change d.1 - p.2 = d.1 - q.2 at hx
  change d.2 + p.1 = d.2 + q.1 at hy
  exact Prod.ext (by omega) (by omega)

private theorem affineQuarter_adj (d a b : Cell37) :
    latticeAdj (affineQuarter d a) (affineQuarter d b) ↔ latticeAdj a b := by
  simp only [latticeAdj, affineQuarter]
  constructor <;> intro h <;> rcases h with h | h | h | h <;> omega

private noncomputable def affineQuarterIso (s : Shape37) (d : Cell37)
    (hd : s.image (affineQuarter d) = s) : cellGraph s ≃g cellGraph s where
  toEquiv := Equiv.ofBijective (fun p => ⟨affineQuarter d p.1, by
    have hp := Finset.mem_image_of_mem (affineQuarter d) (show p.1 ∈ s from p.2)
    rw [hd] at hp
    exact hp⟩)
    ⟨fun a b h => Subtype.ext (affineQuarter_injective d (congrArg Subtype.val h)), by
      intro b
      have hb : b.1 ∈ s.image (affineQuarter d) := by rw [hd]; exact b.2
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hb
      exact ⟨⟨a,ha⟩, Subtype.ext he⟩⟩
  map_rel_iff' := affineQuarter_adj d _ _

private theorem no_quarter_edge_swap (d a b : Cell37)
    (ha : affineQuarter d a = b) (hb : affineQuarter d b = a) :
    a = b := by
  have hax := congrArg Prod.fst ha
  have hay := congrArg Prod.snd ha
  have hbx := congrArg Prod.fst hb
  have hby := congrArg Prod.snd hb
  simp only [affineQuarter] at hax hay hbx hby
  exact Prod.ext (by omega) (by omega)

/-- A normalized shape fixed by a quarter turn has a quarter-turn center at one of its cells. -/
theorem quarter_center {k : ℕ} (a : ↥(fixedBy (Eligible k) (r 1 : DihedralGroup 4))) :
    ∃ c ∈ a.1.1, ∀ p ∈ a.1.1, (c.1 + c.2 - p.2, c.2 - c.1 + p.1) ∈ a.1.1 := by
  classical
  let s : Shape37 := a.1.1
  let d := offset37 (symShape (r 1) s)
  have hs : s ∈ eligibleShapes k := a.1.2
  have hf : (r 1 : DihedralGroup 4) • a.1 = a.1 := a.2
  have h : norm37 (symShape (r 1) s) = s := congrArg Subtype.val hf
  have hd : s.image (affineQuarter d) = s := by
    calc
      s.image (affineQuarter d) = translate37 d (symShape (r 1) s) := ?_
      _ = s := h
    unfold translate37 symShape
    rw [Finset.image_image]
    congr 1
    funext p
    change (d.1 - p.2, d.2 + p.1) = (-p.2 + d.1, p.1 + d.2)
    ext <;> omega
  have ht : (cellGraph s).IsTree :=
    fixed_shape_isTree (Finset.mem_filter.mp hs).1 (Finset.mem_filter.mp hs).2
  rcases tree_iso_fixed_vertex_or_edge ht (affineQuarterIso s d hd) with ⟨c, hc⟩ | ⟨u,v,huv,hu,hv⟩
  · have hcenter : affineQuarter d c.1 = c.1 := congrArg Subtype.val hc
    have hx := congrArg Prod.fst hcenter
    have hy := congrArg Prod.snd hcenter
    simp only [affineQuarter] at hx hy
    refine ⟨c.1, c.2, fun p hp => ?_⟩
    have hm := Finset.mem_image_of_mem (affineQuarter d) hp
    rw [hd] at hm
    have eq : affineQuarter d p = (c.val.1 + c.val.2 - p.2, c.val.2 - c.val.1 + p.1) := by
      exact Prod.ext (by dsimp [affineQuarter]; omega) (by dsimp [affineQuarter]; omega)
    rwa [eq] at hm
  · have he := no_quarter_edge_swap d u.1 v.1 (congrArg Subtype.val hu) (congrArg Subtype.val hv)
    exact (huv.ne (Subtype.ext he)).elim

theorem bridge_height_between {s : Shape37}
    (ht : tree37 s) (hc : (cellGraph s).Connected)
    (p q : ↑(s : Set Cell37)) {x y : ℤ}
    (left : p.1.1 ≤ x) (right : x < q.1.1)
    (h₁ : (x, y) ∈ s) (h₂ : (x + 1, y) ∈ s) :
    min p.1.2 q.1.2 ≤ y ∧ y ≤ max p.1.2 q.1.2 := by
  let cut : Set ↑(s : Set Cell37) := {v | v.1.1 ≤ x}
  obtain ⟨path, hpath⟩ := hc.exists_isPath p q
  obtain ⟨e, he, hl, hr⟩ := path.exists_boundary_dart cut
    (show p ∈ cut from left) (show q ∉ cut from not_le.mpr right)
  have heAdj : latticeAdj e.fst.1 e.snd.1 := e.adj
  change e.fst.1.1 ≤ x at hl
  change ¬ e.snd.1.1 ≤ x at hr
  have coords : e.fst.1.1 = x ∧ e.snd.1.1 = x + 1 ∧ e.fst.1.2 = e.snd.1.2 := by
    rcases heAdj with h | h | h | h <;> omega
  have src : (x, e.fst.1.2) ∈ s := by
    simpa only [← coords.1, Prod.eta] using (show e.fst.1 ∈ s from e.fst.2)
  have dst : (x+1, e.fst.1.2) ∈ s := by
    simpa only [← coords.2.1, coords.2.2, Prod.eta] using (show e.snd.1 ∈ s from e.snd.2)
  have hy := col_intersection_unique ht (show x < x+1 by omega) src dst h₁ h₂
  have hm : e.fst ∈ path.support := path.dart_fst_mem_support_of_mem_darts he
  simpa only [hy] using (support_rectangle ht hpath.isTrail hm).2

private theorem quarter_neighbors {s : Shape37} {c : Cell37}
    (hc : c ∈ s) (conn : (cellGraph s).Connected)
    (hs : ∀ p ∈ s, (c.1 + c.2 - p.2, c.2 - c.1 + p.1) ∈ s)
    (hne : ∃ p ∈ s, p ≠ c) :
    (c.1+1,c.2) ∈ s ∧ (c.1,c.2+1) ∈ s ∧ (c.1-1,c.2) ∈ s ∧ (c.1,c.2-1) ∈ s := by
  have rotate (p q : Cell37) (hp : p ∈ s)
      (hx : c.1 + c.2 - p.2 = q.1) (hy : c.2 - c.1 + p.1 = q.2) : q ∈ s := by
    have h := hs p hp
    rwa [show (c.1 + c.2 - p.2, c.2 - c.1 + p.1) = q from Prod.ext hx hy] at h
  have eastToNorth (he : (c.1+1,c.2) ∈ s) : (c.1,c.2+1) ∈ s :=
    rotate _ _ he (by dsimp; omega) (by dsimp; omega)
  have northToWest (he : (c.1,c.2+1) ∈ s) : (c.1-1,c.2) ∈ s :=
    rotate _ _ he (by dsimp; omega) (by dsimp; omega)
  have westToSouth (he : (c.1-1,c.2) ∈ s) : (c.1,c.2-1) ∈ s :=
    rotate _ _ he (by dsimp; omega) (by dsimp; omega)
  have southToEast (he : (c.1,c.2-1) ∈ s) : (c.1+1,c.2) ∈ s :=
    rotate _ _ he (by dsimp; omega) (by dsimp; omega)
  obtain ⟨p,hp,hne⟩ := hne
  let u : ↑(s : Set Cell37) := ⟨c,hc⟩
  let v : ↑(s : Set Cell37) := ⟨p,hp⟩
  obtain ⟨walk, _⟩ := conn.exists_isPath u v
  have hnil : ¬ walk.Nil := Walk.not_nil_of_ne (fun h => hne (congrArg Subtype.val h).symm)
  have near : latticeAdj c walk.snd.1 := walk.adj_snd hnil
  have he : (c.1+1,c.2) ∈ s := by
    have hm : walk.snd.1 ∈ s := walk.snd.2
    rcases near with h | h | h | h
    · simpa only [← h.1, ← h.2, Prod.eta] using hm
    · exact southToEast (westToSouth (by simpa only [← h.1, ← h.2, Prod.eta] using hm))
    · exact southToEast (westToSouth (northToWest (by
        simpa only [← h.1, ← h.2, Prod.eta] using hm)))
    · exact southToEast (by simpa only [← h.1, ← h.2, Prod.eta] using hm)
  have hn := eastToNorth he
  have hw := northToWest hn
  exact ⟨he, hn, hw, westToSouth hw⟩

/-- All cells of a quarter-turn invariant tree lie on the two axes through its center cell. -/
theorem quarter_on_axes {k : ℕ} (a : ↥(fixedBy (Eligible k) (r 1 : DihedralGroup 4))) :
    ∃ c ∈ a.1.1, (∀ p ∈ a.1.1, p.1 = c.1 ∨ p.2 = c.2) ∧
      (∀ p ∈ a.1.1, (c.1 + c.2 - p.2, c.2 - c.1 + p.1) ∈ a.1.1) := by
  classical
  let s : Shape37 := a.1.1
  obtain ⟨c,hc,hsym⟩ := quarter_center a
  refine ⟨c,hc,?_,hsym⟩
  have hs : s ∈ eligibleShapes k := a.1.2
  obtain ⟨hfix, htree⟩ := Finset.mem_filter.mp hs
  have conn := (fixed_shape hfix).2
  intro p hp
  by_contra! hoff
  obtain ⟨he,hn,hw,hsouth⟩ := quarter_neighbors hc conn hsym
    ⟨p,hp,fun e => hoff.1 (congrArg Prod.fst e)⟩
  let q : ↑(s : Set Cell37) := if c.2 < p.2 then ⟨(c.1,c.2+1),hn⟩ else ⟨(c.1,c.2-1),hsouth⟩
  have hqx : q.1.1 = c.1 := by dsimp [q]; split <;> rfl
  have hy : (c.2 < p.2 ∧ c.2 < q.1.2) ∨ (p.2 < c.2 ∧ q.1.2 < c.2) := by
    dsimp [q]
    split <;> dsimp <;> omega
  let v : ↑(s : Set Cell37) := ⟨p,hp⟩
  rcases lt_or_gt_of_ne hoff.1 with hx | hx
  · have hc' : (c.1-1+1,c.2) ∈ s := by
      have h : c.1-1+1 = c.1 := by omega
      simpa only [h, Prod.eta] using hc
    have h := bridge_height_between htree conn v q
      (show v.1.1 ≤ c.1-1 from by change p.1 ≤ c.1-1; omega)
      (show c.1-1 < q.1.1 by omega) hw hc'
    change min p.2 q.1.2 ≤ c.2 ∧ c.2 ≤ max p.2 q.1.2 at h
    omega
  · have h := bridge_height_between htree conn q v (show q.1.1 ≤ c.1 by omega)
      (show c.1 < v.1.1 from hx) (show (c.1,c.2) ∈ s from hc) he
    change min q.1.2 p.2 ≤ c.2 ∧ c.2 ≤ max q.1.2 p.2 at h
    omega

end PolyominoCount
