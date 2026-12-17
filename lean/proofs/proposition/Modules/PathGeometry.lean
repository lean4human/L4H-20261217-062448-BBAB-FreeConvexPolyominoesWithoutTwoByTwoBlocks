import FixedShapes

namespace PolyominoCount

open SimpleGraph
open scoped Sym2

private theorem support_in_cut {V : Type} {G : SimpleGraph V} {u v x : V}
    {path : G.Walk u v} (trail : path.IsTrail) (hx : x ∈ path.support) {cut : Set V}
    (crossing : ∀ a b : G.Dart, a.fst ∈ cut → a.snd ∉ cut → b.fst ∈ cut → b.snd ∉ cut →
      a.edge = b.edge) (hu : u ∈ cut) (hv : v ∈ cut) : x ∈ cut := by
  classical

  by_contra houtside
  obtain ⟨a, ha, hau, hav⟩ := (path.takeUntil x hx).exists_boundary_dart cut hu houtside
  obtain ⟨b, hb, hbu, hbv⟩ := (path.dropUntil x hx).reverse.exists_boundary_dart cut hv houtside
  have he₁ : a.edge ∈ (path.takeUntil x hx).edges := List.mem_map_of_mem ha
  have he₂ : b.edge ∈ (path.dropUntil x hx).edges := by
    simpa only [Walk.edges_reverse, List.mem_reverse] using
      (show b.edge ∈ (path.dropUntil x hx).reverse.edges from List.mem_map_of_mem hb)
  rw [← crossing a b hau hav hbu hbv] at he₂
  exact (trail.disjoint_edges_takeUntil_dropUntil hx) he₁ he₂

private theorem cut_complement {V : Type} {G : SimpleGraph V} {cut : Set V}
    (crossing : ∀ a b : G.Dart, a.fst ∈ cut → a.snd ∉ cut → b.fst ∈ cut → b.snd ∉ cut →
      a.edge = b.edge) :
    ∀ a b : G.Dart, a.fst ∈ cutᶜ → a.snd ∉ cutᶜ → b.fst ∈ cutᶜ → b.snd ∉ cutᶜ →
      a.edge = b.edge := by
  classical
  intro a b ha₁ ha₂ hb₁ hb₂
  simpa only [Dart.edge_symm] using crossing a.symm b.symm (not_not.mp ha₂) ha₁ (not_not.mp hb₂) hb₁

private theorem firstCut {s : Shape37} (hs : tree37 s) (cut : ℤ)
    (a b : (cellGraph s).Dart) (ha₁ : a.fst.1.1 ≤ cut) (ha₂ : cut < a.snd.1.1)
    (hb₁ : b.fst.1.1 ≤ cut) (hb₂ : cut < b.snd.1.1) : a.edge = b.edge := by
  have along (d : (cellGraph s).Dart) (h₁ : d.fst.1.1 ≤ cut) (h₂ : cut < d.snd.1.1) :
      d.fst.1.1 = cut ∧ d.snd.1.1 = cut+1 ∧ d.fst.1.2 = d.snd.1.2 := by
    have adj : latticeAdj d.fst.1 d.snd.1 := d.adj
    rcases adj with h | h | h | h <;> omega
  obtain ⟨haf, has, hat⟩ := along a ha₁ ha₂
  obtain ⟨hbf, hbs, hbt⟩ := along b hb₁ hb₂
  have membership (p : ↑(s : Set Cell37)) : (p.1.1,p.1.2) ∈ s := p.2
  have ha₃ : (cut,a.fst.1.2) ∈ s := by simpa only [haf] using membership a.fst
  have ha₄ : (cut+1,a.fst.1.2) ∈ s := by simpa only [has, ← hat] using membership a.snd
  have hb₃ : (cut,b.fst.1.2) ∈ s := by simpa only [hbf] using membership b.fst
  have hb₄ : (cut+1,b.fst.1.2) ∈ s := by simpa only [hbs, ← hbt] using membership b.snd
  have he := col_intersection_unique hs (show cut < cut+1 by omega) ha₃ ha₄ hb₃ hb₄
  have fst_eq : a.fst = b.fst := Subtype.ext (Prod.ext (by omega) he)
  have snd_eq : a.snd = b.snd := Subtype.ext (Prod.ext (by omega) (by omega))
  show s(a.fst, a.snd) = s(b.fst, b.snd)
  rw [fst_eq, snd_eq]

private theorem secondCut {s : Shape37} (hs : tree37 s) (cut : ℤ)
    (a b : (cellGraph s).Dart) (ha₁ : a.fst.1.2 ≤ cut) (ha₂ : cut < a.snd.1.2)
    (hb₁ : b.fst.1.2 ≤ cut) (hb₂ : cut < b.snd.1.2) : a.edge = b.edge := by
  have along (d : (cellGraph s).Dart) (h₁ : d.fst.1.2 ≤ cut) (h₂ : cut < d.snd.1.2) :
      d.fst.1.2 = cut ∧ d.snd.1.2 = cut+1 ∧ d.fst.1.1 = d.snd.1.1 := by
    have adj : latticeAdj d.fst.1 d.snd.1 := d.adj
    rcases adj with h | h | h | h <;> omega
  obtain ⟨haf, has, hat⟩ := along a ha₁ ha₂
  obtain ⟨hbf, hbs, hbt⟩ := along b hb₁ hb₂
  have membership (p : ↑(s : Set Cell37)) : (p.1.1,p.1.2) ∈ s := p.2
  have ha₃ : (a.fst.1.1,cut) ∈ s := by simpa only [haf] using membership a.fst
  have ha₄ : (a.fst.1.1,cut+1) ∈ s := by simpa only [has, ← hat] using membership a.snd
  have hb₃ : (b.fst.1.1,cut) ∈ s := by simpa only [hbf] using membership b.fst
  have hb₄ : (b.fst.1.1,cut+1) ∈ s := by simpa only [hbs, ← hbt] using membership b.snd
  have he := row_intersection_unique hs (show cut < cut+1 by omega) ha₃ ha₄ hb₃ hb₄
  have fst_eq : a.fst = b.fst := Subtype.ext (Prod.ext he (by omega))
  have snd_eq : a.snd = b.snd := Subtype.ext (Prod.ext (by omega) (by omega))
  show s(a.fst, a.snd) = s(b.fst, b.snd)
  rw [fst_eq, snd_eq]

private theorem support_coord_interval {V : Type} {G : SimpleGraph V} {u v x : V}
    {path : G.Walk u v} (trail : path.IsTrail) (hx : x ∈ path.support) (coord : V → ℤ)
    (crossing : ∀ (cut : ℤ) (a b : G.Dart), coord a.fst ≤ cut → cut < coord a.snd →
      coord b.fst ≤ cut → cut < coord b.snd → a.edge = b.edge) :
    min (coord u) (coord v) ≤ coord x ∧ coord x ≤ max (coord u) (coord v) := by
  have crosses (cut : ℤ) (a b : G.Dart) (ha₁ : a.fst ∈ {p | coord p ≤ cut})
      (ha₂ : a.snd ∉ {p | coord p ≤ cut}) (hb₁ : b.fst ∈ {p | coord p ≤ cut})
      (hb₂ : b.snd ∉ {p | coord p ≤ cut}) : a.edge = b.edge :=
    crossing cut a b ha₁ (lt_of_not_ge ha₂) hb₁ (lt_of_not_ge hb₂)
  constructor
  · by_contra! h
    have hux : u ∈ ({p | coord p ≤ coord x} : Set V)ᶜ := not_le_of_gt (h.trans_le (min_le_left _ _))
    have hvx : v ∈ ({p | coord p ≤ coord x} : Set V)ᶜ := not_le_of_gt (h.trans_le (min_le_right _ _))
    exact (support_in_cut trail hx (cut_complement (crosses (coord x))) hux hvx) (show coord x ≤ coord x from le_rfl)
  · exact support_in_cut trail hx (crosses (max (coord u) (coord v)))
      (show coord u ≤ max (coord u) (coord v) from le_max_left _ _)
      (show coord v ≤ max (coord u) (coord v) from le_max_right _ _)

theorem support_rectangle {s : Shape37} (hs : tree37 s) {u v x : ↑(s : Set Cell37)}
    {path : (cellGraph s).Walk u v} (trail : path.IsTrail) (hx : x ∈ path.support) :
    (min u.1.1 v.1.1 ≤ x.1.1 ∧ x.1.1 ≤ max u.1.1 v.1.1) ∧
    (min u.1.2 v.1.2 ≤ x.1.2 ∧ x.1.2 ≤ max u.1.2 v.1.2) :=
  ⟨support_coord_interval trail hx (fun p => p.1.1) (firstCut hs),
    support_coord_interval trail hx (fun p => p.1.2) (secondCut hs)⟩

end PolyominoCount
