import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace PolyominoCount

open SimpleGraph

/-- An automorphism of a nonempty finite tree fixes a vertex or interchanges the
endpoints of an edge. Delete all leaves together to retain the automorphism. -/
theorem tree_iso_fixed_vertex_or_edge {V : Type} [Fintype V]
    {G : SimpleGraph V} (hG : G.IsTree) (f : G ≃g G) :
    (∃ v, f v = v) ∨ ∃ u v, G.Adj u v ∧ f u = v ∧ f v = u := by
  classical
  suffices aux : ∀ (n : ℕ) (W : Type) [Fintype W] (H : SimpleGraph W),
      Fintype.card W = n → H.IsTree → ∀ e : H ≃g H,
      (∃ v, e v = v) ∨ ∃ u v, H.Adj u v ∧ e u = v ∧ e v = u by
    exact aux _ V G rfl hG f
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ H hn hH e
    have : Nonempty W := hH.connected.nonempty
    cases subsingleton_or_nontrivial W with
    | inl h =>
      exact Or.inl ⟨Classical.choice inferInstance, Subsingleton.elim _ _⟩
    | inr h =>
      let : DecidableRel H.Adj := Classical.decRel _
      let keep : Set W := {v | H.degree v ≠ 1}
      by_cases hk : keep.Nonempty
      · have leaf_isolated_in_walk (v : W) (hv : v ∉ keep) :
            (H.neighborSet v).Subsingleton := by
          have hv' : H.degree v = 1 := by simpa [keep] using hv
          obtain ⟨u, _, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp hv'
          intro a ha b hb
          exact (unique a ha).trans (unique b hb).symm
        have : Nonempty keep := ⟨⟨hk.choose, hk.choose_spec⟩⟩
        have htree : (H.induce keep).IsTree :=
          ⟨⟨hH.connected.preconnected.induce_of_degree_eq_one leaf_isolated_in_walk⟩,
            hH.isAcyclic.induce keep⟩
        have preserve (v : W) : e v ∈ keep ↔ v ∈ keep := by
          change H.degree (e v) ≠ 1 ↔ H.degree v ≠ 1
          rw [e.degree_eq]
        have restrict : Set.BijOn e keep keep := by
          refine ⟨fun v hv => (preserve v).mpr hv, e.injective.injOn, ?_⟩
          intro v hv
          obtain ⟨w, rfl⟩ := e.surjective v
          exact ⟨w, (preserve w).mp hv, rfl⟩
        obtain ⟨a, ha⟩ := hH.exists_vert_degree_one_of_nontrivial
        have hlt : Fintype.card keep < n :=
          hn ▸ Fintype.card_subtype_lt (p := fun v => v ∈ keep) (x := a)
            (by simpa [keep] using ha)
        rcases ih (Fintype.card keep) hlt _ (H.induce keep) rfl htree (e.induce restrict) with
          ⟨v,hv⟩ | ⟨u,v,hadj,hu,hv⟩
        · exact Or.inl ⟨v.val, congrArg Subtype.val hv⟩
        · exact Or.inr ⟨u.val, v.val, hadj, congrArg Subtype.val hu, congrArg Subtype.val hv⟩
      · have deg_one (v : W) : H.degree v = 1 := by
          by_contra hv
          exact hk ⟨v, hv⟩
        obtain ⟨a, _, _⟩ := hH.exists_ne_and_degree_eq_one
        obtain ⟨b, hab, unique_a⟩ := degree_eq_one_iff_existsUnique_adj.mp (deg_one a)
        obtain ⟨_, _, unique_b⟩ := degree_eq_one_iff_existsUnique_adj.mp (deg_one b)
        have ends {v : W} (walk : H.Walk a v) : v = a ∨ v = b := by
          have walk_closed {u v : W} (p : H.Walk u v) :
              u = a ∨ u = b → v = a ∨ v = b := by
            induction p with
            | nil => exact id
            | @cons u w v edge rest ih' =>
              rintro (rfl | rfl)
              · exact ih' (Or.inr (unique_a _ edge))
              · exact ih' (Or.inl ((unique_b _ edge).trans (unique_b _ hab.symm).symm))
          exact walk_closed walk (Or.inl rfl)
        rcases ends (hH.connected.preconnected a (e a)).some with he | he
        · exact Or.inl ⟨a, he⟩
        · have edge : H.Adj (e a) (e b) := e.map_adj_iff.mpr hab
          rw [he] at edge
          exact Or.inr ⟨a,b,hab,he,(unique_b _ edge).trans (unique_b _ hab.symm).symm⟩

end PolyominoCount
