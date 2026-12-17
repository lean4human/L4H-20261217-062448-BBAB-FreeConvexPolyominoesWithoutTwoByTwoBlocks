import CellGraph

namespace PolyominoCount

open SimpleGraph

private def insertHom (s : Shape37) (p : Cell37) :
    cellGraph s →g cellGraph (insert p s) where
  toFun a := ⟨a.1, Finset.mem_insert_of_mem a.2⟩
  map_rel' h := h

theorem insert_connected {s : Shape37} (hs : (cellGraph s).Connected)
    {p q : Cell37} (hq : q ∈ s) (hadj : latticeAdj p q) :
    (cellGraph (insert p s)).Connected := by
  let base : ↑((insert p s : Shape37) : Set Cell37) := insertHom s p ⟨q, hq⟩
  have toBase (a : ↑((insert p s : Shape37) : Set Cell37)) :
      (cellGraph (insert p s)).Reachable a base := by
    rcases Finset.mem_insert.mp a.2 with h | h
    · exact (show (cellGraph (insert p s)).Adj a base from by
        change latticeAdj a.1 q
        rw [h]
        exact hadj).reachable
    · exact (hs.preconnected ⟨a.1, h⟩ ⟨q,hq⟩).map (insertHom s p)
  exact (connected_iff_exists_forall_reachable _).mpr ⟨base, fun a => (toBase a).symm⟩

theorem move_injective (d : Cell37) : Function.Injective (move37 d) := by
  intro p q he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [move37] at hx hy
  exact Prod.ext (by omega) (by omega)

private def moveHom (s : Shape37) (d : Cell37) : cellGraph s →g cellGraph (translate37 d s) where
  toFun a := ⟨move37 d a.1, Finset.mem_image.mpr ⟨a.1, a.2, rfl⟩⟩
  map_rel' := by
    intro a b h
    change latticeAdj a.1 b.1 at h
    change latticeAdj (move37 d a.1) (move37 d b.1)
    unfold latticeAdj move37 at *
    rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

private theorem move_surj (s : Shape37) (d : Cell37) : Function.Surjective (moveHom s d) := by
  intro a
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp a.2
  exact ⟨⟨x,hx⟩, Subtype.ext he⟩

theorem translate_connected {s : Shape37} (h : (cellGraph s).Connected) (d : Cell37) :
    (cellGraph (translate37 d s)).Connected :=
  h.map (moveHom s d) (move_surj s d)

theorem fixed_shape {k : ℕ} {s : Shape37} (hs : s ∈ fixed37 k) :
    s.card = k+1 ∧ (cellGraph s).Connected := by
  induction k generalizing s with
  | zero =>
    have he : s = {(0,0)} := by simpa [fixed37] using hs
    subst s
    refine ⟨by simp, ?_⟩
    have he (a : ↑(({(0,0)} : Shape37) : Set Cell37)) : a.1 = (0,0) :=
      Finset.mem_singleton.mp a.2
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨(0,0), Finset.mem_singleton_self _⟩, ?_⟩
    intro a
    rw [show a = ⟨(0,0), Finset.mem_singleton_self _⟩ from Subtype.ext (he a)]
  | succ k ih =>
    simp only [fixed37, Finset.mem_biUnion, Finset.mem_image] at hs
    obtain ⟨shape, hshape, added, hadd, rfl⟩ := hs
    obtain ⟨hcard, hconnected⟩ := ih hshape
    simp only [step37, Finset.mem_image, Finset.mem_filter, Finset.mem_biUnion] at hadd
    obtain ⟨new, ⟨⟨neighbor, hneighbor, hnear⟩, hfresh⟩, rfl⟩ := hadd
    have hstep : latticeGraph.Adj neighbor new := latticeAdj_iff_near.mpr hnear
    refine ⟨?_, translate_connected (insert_connected hconnected hneighbor hstep.symm) _⟩
    unfold norm37 translate37
    rw [Finset.card_image_of_injective _ (move_injective _),
      Finset.card_insert_of_notMem hfresh, hcard]

theorem fixed_shape_isTree {k : ℕ} {s : Shape37} (hs : s ∈ fixed37 k)
    (ht : tree37 s) : (cellGraph s).IsTree :=
  ⟨(fixed_shape hs).2, cellGraph_acyclic ht⟩

end PolyominoCount
