import RowGeometry
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PolyominoCount

open SimpleGraph
open scoped Sym2

def latticeAdj (p q : Cell37) : Prop :=
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨ (q.1 = p.1 - 1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 - 1)

def latticeGraph : SimpleGraph Cell37 where
  Adj := latticeAdj
  symm := ⟨by
    intro p q h
    rcases h with h | h | h | h
    · right; left; omega
    · left; omega
    · right; right; right; omega
    · right; right; left; omega⟩
  loopless := ⟨by
    intro p h
    rcases h with h | h | h | h <;> omega⟩

abbrev cellGraph (shape : Shape37) : SimpleGraph ↑(shape : Set Cell37) :=
  latticeGraph.induce _

theorem latticeAdj_iff_near {p q : Cell37} : latticeAdj p q ↔ q ∈ near37 p := by
  simp [latticeAdj, near37, Prod.ext_iff]

private theorem Reachable.preserved {V : Type} {G : SimpleGraph V} {u v : V} {P : V → Prop}
    (path : G.Reachable u v) (closed : ∀ a b, G.Adj a b → P a → P b) (hu : P u) : P v := by
  obtain ⟨walk⟩ := path
  induction walk with
  | nil => exact hu
  | cons edge rest ih => exact ih (closed _ _ edge hu)

theorem vertical_isBridge {shape : Shape37} (hshape : tree37 shape)
    (u v : ↑(shape : Set Cell37)) (hx : v.1.1 = u.1.1) (hy : v.1.2 = u.1.2 + 1) :
    (cellGraph shape).IsBridge s(u, v) := by
  rw [SimpleGraph.isBridge_iff]
  intro reachable
  let lower : ↑(shape : Set Cell37) → Prop := fun p => p.1.2 ≤ u.1.2
  have closed (a b : ↑(shape : Set Cell37))
      (e : ((cellGraph shape).deleteEdges {s(u, v)}).Adj a b) (ha : lower a) : lower b := by
    by_contra hb
    change a.1.2 ≤ u.1.2 at ha
    change ¬ b.1.2 ≤ u.1.2 at hb
    have e' : latticeAdj a.1 b.1 := e.1
    have heights : a.1.2 = u.1.2 ∧ b.1.2 = u.1.2 + 1 ∧ b.1.1 = a.1.1 := by
      rcases e' with e' | e' | e' | e' <;> omega
    obtain ⟨hay, hby, hbx⟩ := heights
    have a_mem : (a.1.1, u.1.2) ∈ shape := by simpa only [← hay, Prod.eta] using (show a.1 ∈ shape from a.2)
    have b_mem : (a.1.1, u.1.2 + 1) ∈ shape := by
      simpa only [← hby, ← hbx, Prod.eta] using (show b.1 ∈ shape from b.2)
    have u_mem : (u.1.1, u.1.2) ∈ shape := u.2
    have v_mem : (u.1.1, u.1.2 + 1) ∈ shape := by
      simpa only [← hy, ← hx, Prod.eta] using (show v.1 ∈ shape from v.2)
    have hax := row_intersection_unique hshape (show u.1.2 < u.1.2 + 1 by omega)
      a_mem b_mem u_mem v_mem
    have hau : a = u := Subtype.ext (Prod.ext hax hay)
    have hbv : b = v := Subtype.ext (Prod.ext (by omega) (by omega))
    have huv : u ≠ v := by
      intro he
      have he' := congrArg (fun p : ↑(shape : Set Cell37) => p.1.2) he
      omega
    exact e.2 (by simp [hau, hbv, huv])
  have h := Reachable.preserved reachable closed (show lower u from le_refl _)
  change v.1.2 ≤ u.1.2 at h
  omega

private def horizontalGraph (shape : Shape37) : SimpleGraph ↑(shape : Set Cell37) where
  Adj a b := a.1.2 = b.1.2 ∧ (b.1.1 = a.1.1 + 1 ∨ a.1.1 = b.1.1 + 1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => by rcases h.2 with h | h <;> omega⟩

private theorem horizontal_acyclic (shape : Shape37) : (horizontalGraph shape).IsAcyclic := by
  apply isAcyclic_iff_forall_adj_isBridge.mpr
  intro u v edge
  have forward (u v : ↑(shape : Set Cell37))
      (hy : u.1.2 = v.1.2) (hx : v.1.1 = u.1.1 + 1) :
      (horizontalGraph shape).IsBridge s(u,v) := by
    rw [isBridge_iff]
    intro path
    let left : ↑(shape : Set Cell37) → Prop := fun a => a.1.2 = u.1.2 ∧ a.1.1 ≤ u.1.1
    have closed (a b : ↑(shape : Set Cell37))
        (step : ((horizontalGraph shape).deleteEdges {s(u,v)}).Adj a b)
        (ha : left a) : left b := by
      obtain ⟨hay, hax⟩ := ha
      obtain ⟨sameRow, near⟩ := step.1
      refine ⟨sameRow.symm.trans hay, ?_⟩
      by_contra hb
      have ha' : a = u := Subtype.ext (Prod.ext (by omega) hay)
      have hb' : b = v := Subtype.ext (Prod.ext (by omega) (by omega))
      have huv : u ≠ v := by
        intro he
        have he' := congrArg (fun a : ↑(shape : Set Cell37) => a.1.1) he
        omega
      exact step.2 (by simp [ha', hb', huv])
    have h := Reachable.preserved path closed (show left u from ⟨rfl, le_refl _⟩)
    exact (not_le_of_gt (show u.1.1 < v.1.1 by omega)) h.2
  rcases edge.2 with hx | hx
  · exact forward u v edge.1 hx
  · rw [Sym2.eq_swap]
    exact forward v u edge.1.symm hx

theorem cellGraph_acyclic {shape : Shape37} (hshape : tree37 shape) :
    (cellGraph shape).IsAcyclic := by
  intro u walk cycle
  have allHorizontal : ∀ e, e ∈ walk.edges → e ∈ (horizontalGraph shape).edgeSet := by
    rintro ⟨a, b⟩ h
    have adj : latticeAdj a.1 b.1 := walk.edges_subset_edgeSet h
    change (horizontalGraph shape).Adj a b
    rcases adj with e | e | e | e
    · exact ⟨e.2.symm, Or.inl e.1⟩
    · exact ⟨e.2.symm, Or.inr (by omega)⟩
    · exact (vertical_isBridge hshape a b e.1 e.2 |>.notMem_edges_of_isCycle cycle h).elim
    · have bridge := vertical_isBridge hshape b a e.1.symm (by omega)
      rw [Sym2.eq_swap] at bridge
      exact (bridge.notMem_edges_of_isCycle cycle h).elim
  exact horizontal_acyclic shape _ (cycle.transfer allHorizontal)

end PolyominoCount
