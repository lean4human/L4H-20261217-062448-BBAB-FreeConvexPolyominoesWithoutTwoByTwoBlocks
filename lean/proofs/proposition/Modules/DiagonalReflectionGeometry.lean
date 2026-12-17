import QuarterTurnGeometry

namespace PolyominoCount

open SimpleGraph DihedralGroup MulAction

def diag (a : ℤ) (p : Cell37) : Cell37 := (a+p.2,p.1-a)

theorem diag_involutive (a : ℤ) : Function.Involutive (diag a) := by
  intro p
  ext <;> dsimp [diag] <;> omega

private theorem diag_adj (a : ℤ) (p q : Cell37) :
    latticeAdj (diag a p) (diag a q) ↔ latticeAdj p q := by
  simp only [diag, latticeAdj]
  constructor <;> intro h <;> rcases h with h | h | h | h <;> omega

def diagIso (s : Shape37) (a : ℤ) (hs : ∀ p ∈ s, diag a p ∈ s) :
    cellGraph s ≃g cellGraph s where
  toFun p := ⟨diag a p.1, hs _ p.2⟩
  invFun p := ⟨diag a p.1, hs _ p.2⟩
  left_inv p := Subtype.ext (diag_involutive a p.1)
  right_inv p := Subtype.ext (diag_involutive a p.1)
  map_rel_iff' := diag_adj a _ _

private theorem diagonal_action_lifts {k : ℕ}
    (a : ↥(fixedBy (Eligible k) (sr 1 : DihedralGroup 4))) :
    ∃ d : ℤ, ∀ p ∈ a.1.1, diag d p ∈ a.1.1 := by
  classical
  let s := a.1.1
  let d := offset37 (symShape (sr 1) s)
  let affine : Cell37 → Cell37 := fun p => (d.1+p.2,d.2+p.1)
  have hfix : (sr 1 : DihedralGroup 4) • a.1 = a.1 := a.2
  have hnorm : norm37 (symShape (sr 1) s) = s := congrArg Subtype.val hfix
  have heq : s.image affine = s := by
    calc
      s.image affine = translate37 d (symShape (sr 1) s) := ?_
      _ = s := hnorm
    unfold translate37 symShape
    rw [Finset.image_image]
    congr 1
    funext p
    change (d.1+p.2,d.2+p.1) = (-(-p.2)+d.1,p.1+d.2)
    ext <;> dsimp <;> omega
  have stable (p : Cell37) (hp : p ∈ s) : affine p ∈ s := by
    have e := Finset.mem_image_of_mem affine hp
    rwa [heq] at e
  have hnonempty : s.Nonempty := by
    have ha : s ∈ eligibleShapes k := a.1.2
    have hc := (fixed_shape (Finset.mem_filter.mp ha).1).1
    exact Finset.card_pos.mp (by omega)
  have comps (p : Cell37) (hp : p ∈ s) : (p.1+d.1+d.2,p.2+d.1+d.2) ∈ s := by
    have h := stable _ (stable p hp)
    have e : affine (affine p) = (p.1+d.1+d.2,p.2+d.1+d.2) := by
      ext <;> dsimp [affine] <;> omega
    rwa [e] at h
  let xs := s.image Prod.fst
  have hn : xs.Nonempty := hnonempty.image _
  let lo := xs.min' hn
  let hi := xs.max' hn
  obtain ⟨p,hp,hlo⟩ := Finset.mem_image.mp (show lo ∈ xs from Finset.min'_mem _ _)
  obtain ⟨q,hq,hhi⟩ := Finset.mem_image.mp (show hi ∈ xs from Finset.max'_mem _ _)
  have hlow : lo ≤ p.1+d.1+d.2 :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst (comps p hp))
  have hhigh : q.1+d.1+d.2 ≤ hi :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst (comps q hq))
  have dy : d.2 = -d.1 := by omega
  refine ⟨d.1, fun p hp => ?_⟩
  have h := stable p hp
  have e : affine p = diag d.1 p := Prod.ext rfl (by dsimp [affine,diag]; omega)
  rwa [e] at h

private theorem diagonal_no_swap (a : ℤ) (p q : Cell37)
    (h : latticeAdj p q) (hp : diag a p = q) (hq : diag a q = p) : False := by
  have hpx := congrArg Prod.fst hp
  have hpy := congrArg Prod.snd hp
  have hqx := congrArg Prod.fst hq
  have hqy := congrArg Prod.snd hq
  dsimp [diag] at hpx hpy hqx hqy
  rcases h with h | h | h | h <;> omega

private theorem diagonal_fixed_vertices_not_adj (a : ℤ) (p q : Cell37)
    (h : latticeAdj p q) (hp : diag a p = p) (hq : diag a q = q) : False := by
  have he := congrArg Prod.fst hp
  have hf := congrArg Prod.fst hq
  dsimp [diag] at he hf
  rcases h with h | h | h | h <;> omega

private theorem automorphism_fixes_neighbor_on_path {V : Type} {G : SimpleGraph V}
    (ht : G.IsTree) (e : G ≃g G) {u v : V} (hu : e u = u) (hv : e v = v)
    (p : G.Walk u v) (hp : p.IsPath) : e p.snd = p.snd := by
  let p' := (p.map e.toHom).copy hu hv
  have hp' : p'.IsPath := (Walk.isPath_copy _ _ _).mpr (hp.map e.injective)
  have eq : p' = p := (ht.existsUnique_path u v).unique hp' hp
  have step : e p.snd = p'.snd := by
    unfold p'
    cases p <;> simp [Walk.snd, hu, Walk.map]
  exact step.trans (congrArg (fun q : G.Walk u v => q.snd) eq)

/-- Diagonal reflection of an eligible shape has exactly one fixed cell. -/
theorem diagonal_unique_center {k : ℕ}
    (a : ↥(fixedBy (Eligible k) (sr 1 : DihedralGroup 4))) :
    ∃ c ∈ a.1.1, (∀ p ∈ a.1.1, diag (c.1-c.2) p ∈ a.1.1) ∧
      ∀ p ∈ a.1.1, p.1-p.2 = c.1-c.2 → p = c := by
  classical
  let s := a.1.1
  have hs : s ∈ eligibleShapes k := a.1.2
  obtain ⟨hfix,htree⟩ := Finset.mem_filter.mp hs
  have ht := fixed_shape_isTree hfix htree
  obtain ⟨d,hd⟩ := diagonal_action_lifts a
  let e := diagIso s d hd
  rcases tree_iso_fixed_vertex_or_edge ht e with ⟨c,hc⟩ | ⟨u,v,euv,hu,hv⟩
  · have hcd : d = c.1.1-c.1.2 := by
      have h := congrArg (fun u : ↑(s : Set Cell37) => u.1.1) hc
      change d+c.1.2 = c.1.1 at h
      omega
    refine ⟨c.1,c.2,hcd ▸ hd,fun p hp hdiff => ?_⟩
    let u : ↑(s : Set Cell37) := ⟨p,hp⟩
    have hu : e u = u := by
      apply Subtype.ext
      change diag d p = p
      ext <;> dsimp [diag] <;> omega
    by_contra hn
    obtain ⟨q,hq⟩ := ht.connected.exists_isPath c u
    have hnil : ¬ q.Nil := Walk.not_nil_of_ne (fun e => hn (congrArg Subtype.val e).symm)
    exact diagonal_fixed_vertices_not_adj d c.1 q.snd.1 (q.adj_snd hnil)
      (congrArg Subtype.val hc) (congrArg Subtype.val (automorphism_fixes_neighbor_on_path ht e hc hu q hq))
  · exact (diagonal_no_swap d u.1 v.1 euv (congrArg Subtype.val hu) (congrArg Subtype.val hv)).elim

theorem diagonal_card_odd {k : ℕ}
    (a : ↥(fixedBy (Eligible k) (sr 1 : DihedralGroup 4))) : k % 2 = 0 := by
  classical
  let s := a.1.1
  obtain ⟨c,hc,hstable,hunique⟩ := diagonal_unique_center a
  let d := c.1-c.2
  let lower := s.filter (fun p => p.1-p.2 < d)
  let upper := s.filter (fun p => d < p.1-p.2)
  have hEq : lower.image (diag d) = upper := by
    ext p
    constructor
    · intro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hqs,hql⟩ := Finset.mem_filter.mp hq
      exact Finset.mem_filter.mpr ⟨hstable q hqs, by dsimp [diag]; omega⟩
    · intro hp
      obtain ⟨hps,hpu⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_image.mpr ⟨diag d p, Finset.mem_filter.mpr
        ⟨hstable p hps,by dsimp [diag]; omega⟩, diag_involutive d p⟩
  have hJoin : insert c (lower ∪ upper) = s := by
    ext p
    simp only [lower,upper,Finset.mem_insert,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (rfl | ⟨hp,_⟩ | ⟨hp,_⟩)
      · exact hc
      · exact hp
      · exact hp
    · intro hp
      rcases lt_trichotomy (p.1-p.2) d with h | h | h
      · exact Or.inr (Or.inl ⟨hp,h⟩)
      · exact Or.inl (hunique p hp h)
      · exact Or.inr (Or.inr ⟨hp,h⟩)
  have disj : Disjoint lower upper := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have h₁ := (Finset.mem_filter.mp hp).2
    have h₂ := (Finset.mem_filter.mp hq).2
    omega
  have rootOutside : c ∉ lower ∪ upper := by
    simp [lower,upper,d]
  have cardUpper : upper.card = lower.card := by
    rw [← hEq, Finset.card_image_of_injective _ (diag_involutive d).injective]
  have hcard : s.card = 2*lower.card+1 := by
    rw [← hJoin, Finset.card_insert_of_notMem rootOutside, Finset.card_union_of_disjoint disj,
      cardUpper]
    omega
  have hs : s ∈ eligibleShapes k := a.1.2
  have hsize := (fixed_shape (Finset.mem_filter.mp hs).1).1
  omega

theorem diagonal_fixed_count_of_odd_offset (k : ℕ) (hk : k % 2 ≠ 0) :
    (fixedCount k (sr 1) : ℤ) = diagonal k := by
  unfold diagonal
  rw [ite_eq_right hk]
  change (Nat.card ↥(fixedBy (Eligible k) (sr 1 : DihedralGroup 4)) : ℤ) = 0
  have h : IsEmpty ↥(fixedBy (Eligible k) (sr 1 : DihedralGroup 4)) :=
    ⟨fun a => hk (diagonal_card_odd a)⟩
  rw [show Nat.card ↥(fixedBy (Eligible k) (sr 1 : DihedralGroup 4)) = 0 from
    Nat.card_eq_zero.mpr (Or.inl h)]
  rfl

private theorem diagonal_northeast_empty {s : Shape37} {c p : Cell37}
    (hc : c ∈ s) (hp : p ∈ s) (ht : tree37 s) (hconn : (cellGraph s).Connected)
    (sym : ∀ u ∈ s, diag (c.1-c.2) u ∈ s)
    (hx : c.1 < p.1) (hy : c.2 < p.2) : False := by
  let u : ↑(s : Set Cell37) := ⟨c,hc⟩
  let v : ↑(s : Set Cell37) := ⟨p,hp⟩
  obtain ⟨walk,hw⟩ := hconn.exists_isPath u v
  have hnil : ¬ walk.Nil := Walk.not_nil_of_ne (fun h => by
    have e := congrArg (fun a : ↑(s : Set Cell37) => a.1.1) h
    change c.1 = p.1 at e
    omega)
  have region := support_rectangle ht hw.isTrail (walk.getVert_mem_support 1)
  change (min c.1 p.1 ≤ walk.snd.1.1 ∧ _) ∧
    (min c.2 p.2 ≤ walk.snd.1.2 ∧ _) at region
  have adjacent : latticeAdj c walk.snd.1 := walk.adj_snd hnil
  have first : (c.1+1,c.2) ∈ s ∨ (c.1,c.2+1) ∈ s := by
    have hm : walk.snd.1 ∈ s := walk.snd.2
    rcases adjacent with h | h | h | h
    · exact Or.inl (by simpa only [← h.1, ← h.2, Prod.eta] using hm)
    · omega
    · exact Or.inr (by simpa only [← h.1, ← h.2, Prod.eta] using hm)
    · omega
  have eastToNorth (he : (c.1+1,c.2) ∈ s) : (c.1,c.2+1) ∈ s := by
    have hh := sym _ he
    have e : diag (c.1-c.2) (c.1+1,c.2) = (c.1,c.2+1) :=
      Prod.ext (by dsimp [diag]; omega) (by dsimp [diag]; omega)
    rwa [e] at hh
  have northToEast (hn : (c.1,c.2+1) ∈ s) : (c.1+1,c.2) ∈ s := by
    have hh := sym _ hn
    have e : diag (c.1-c.2) (c.1,c.2+1) = (c.1+1,c.2) :=
      Prod.ext (by dsimp [diag]; omega) (by dsimp [diag]; omega)
    rwa [e] at hh
  have he : (c.1+1,c.2) ∈ s := first.elim id northToEast
  have hn := eastToNorth he
  let n : ↑(s : Set Cell37) := ⟨(c.1,c.2+1),hn⟩
  have h := bridge_height_between ht hconn n v
    (show n.1.1 ≤ c.1 from le_rfl) (show c.1 < v.1.1 from hx) hc he
  change min (c.2+1) p.2 ≤ c.2 ∧ _ at h
  omega

private theorem diagonal_southwest_empty {s : Shape37} {c p : Cell37}
    (hc : c ∈ s) (hp : p ∈ s) (ht : tree37 s) (hconn : (cellGraph s).Connected)
    (sym : ∀ u ∈ s, diag (c.1-c.2) u ∈ s)
    (hx : p.1 < c.1) (hy : p.2 < c.2) : False := by
  let u : ↑(s : Set Cell37) := ⟨c,hc⟩
  let v : ↑(s : Set Cell37) := ⟨p,hp⟩
  obtain ⟨walk,hw⟩ := hconn.exists_isPath u v
  have hnil : ¬ walk.Nil := Walk.not_nil_of_ne (fun h => by
    have e := congrArg (fun a : ↑(s : Set Cell37) => a.1.1) h
    change c.1 = p.1 at e
    omega)
  have region := support_rectangle ht hw.isTrail (walk.getVert_mem_support 1)
  change (_ ∧ walk.snd.1.1 ≤ max c.1 p.1) ∧
    (_ ∧ walk.snd.1.2 ≤ max c.2 p.2) at region
  have adjacent : latticeAdj c walk.snd.1 := walk.adj_snd hnil
  have first : (c.1-1,c.2) ∈ s ∨ (c.1,c.2-1) ∈ s := by
    have hm : walk.snd.1 ∈ s := walk.snd.2
    rcases adjacent with h | h | h | h
    · omega
    · exact Or.inl (by simpa only [← h.1, ← h.2, Prod.eta] using hm)
    · omega
    · exact Or.inr (by simpa only [← h.1, ← h.2, Prod.eta] using hm)
  have westToSouth (he : (c.1-1,c.2) ∈ s) : (c.1,c.2-1) ∈ s := by
    have hh := sym _ he
    have e : diag (c.1-c.2) (c.1-1,c.2) = (c.1,c.2-1) :=
      Prod.ext (by dsimp [diag]; omega) (by dsimp [diag]; omega)
    rwa [e] at hh
  have southToWest (hn : (c.1,c.2-1) ∈ s) : (c.1-1,c.2) ∈ s := by
    have hh := sym _ hn
    have e : diag (c.1-c.2) (c.1,c.2-1) = (c.1-1,c.2) :=
      Prod.ext (by dsimp [diag]; omega) (by dsimp [diag]; omega)
    rwa [e] at hh
  have he : (c.1-1,c.2) ∈ s := first.elim id southToWest
  have hn := westToSouth he
  let n : ↑(s : Set Cell37) := ⟨(c.1,c.2-1),hn⟩
  have hc' : (c.1-1+1,c.2) ∈ s := by
    have h : c.1-1+1 = c.1 := by omega
    simpa only [h] using hc
  have h := bridge_height_between ht hconn v n
    (show v.1.1 ≤ c.1-1 from by change p.1 ≤ c.1-1; omega)
    (show c.1-1 < n.1.1 from by change c.1-1 < c.1; omega) he hc'
  change _ ∧ c.2 ≤ max p.2 (c.2-1) at h
  omega

/-- A diagonal reflection confines the two halves of the shape to the two
quadrants opposite across its diagonal, including their boundary axes. -/
theorem diagonal_in_quadrants {k : ℕ}
    (a : ↥(fixedBy (Eligible k) (sr 1 : DihedralGroup 4))) :
    ∃ c ∈ a.1.1, (∀ p ∈ a.1.1, diag (c.1-c.2) p ∈ a.1.1) ∧
      (∀ p ∈ a.1.1,
        (c.1 ≤ p.1 ∧ p.2 ≤ c.2) ∨ (p.1 ≤ c.1 ∧ c.2 ≤ p.2)) := by
  classical
  obtain ⟨c,hc,hsym,_⟩ := diagonal_unique_center a
  have hs : a.1.1 ∈ eligibleShapes k := a.1.2
  obtain ⟨hfixed,htree⟩ := Finset.mem_filter.mp hs
  have conn := (fixed_shape hfixed).2
  refine ⟨c,hc,hsym,fun p hp => ?_⟩
  by_contra hn
  have h : (c.1 < p.1 ∧ c.2 < p.2) ∨ (p.1 < c.1 ∧ p.2 < c.2) := by omega
  rcases h with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact diagonal_northeast_empty hc hp htree conn hsym hx hy
  · exact diagonal_southwest_empty hc hp htree conn hsym hx hy

theorem southeast_neighbor {s : Shape37} {c p : Cell37}
    (hc : c ∈ s) (hp : p ∈ s) (ht : tree37 s) (conn : (cellGraph s).Connected)
    (hx : c.1 ≤ p.1) (hy : p.2 ≤ c.2) (hne : p ≠ c) :
    (c.1+1,c.2) ∈ s ∨ (c.1,c.2-1) ∈ s := by
  let u : ↑(s : Set Cell37) := ⟨c,hc⟩
  let v : ↑(s : Set Cell37) := ⟨p,hp⟩
  obtain ⟨walk, hwalk⟩ := conn.exists_isPath u v
  have hnil : ¬ walk.Nil := Walk.not_nil_of_ne (fun h => hne (congrArg Subtype.val h).symm)
  have region := support_rectangle ht hwalk.isTrail (walk.getVert_mem_support 1)
  change (min c.1 p.1 ≤ walk.snd.1.1 ∧ _) ∧
    (_ ∧ walk.snd.1.2 ≤ max c.2 p.2) at region
  have edge : latticeAdj c walk.snd.1 := walk.adj_snd hnil
  have hm : walk.snd.1 ∈ s := walk.snd.2
  rcases edge with h | h | h | h
  · exact Or.inl (by simpa only [← h.1, ← h.2, Prod.eta] using hm)
  · omega
  · omega
  · exact Or.inr (by simpa only [← h.1, ← h.2, Prod.eta] using hm)

theorem diagonal_when_four_arms {s : Shape37} {c p : Cell37}
    (hc : c ∈ s) (hp : p ∈ s) (ht : tree37 s) (conn : (cellGraph s).Connected)
    (east : (c.1+1,c.2) ∈ s) (south : (c.1,c.2-1) ∈ s)
    (hx : c.1 ≤ p.1) (hy : p.2 ≤ c.2) :
    p.1 = c.1 ∨ p.2 = c.2 := by
  by_contra! h
  let u : ↑(s : Set Cell37) := ⟨(c.1,c.2-1),south⟩
  let v : ↑(s : Set Cell37) := ⟨p,hp⟩
  have h' := bridge_height_between ht conn u v (show u.1.1 ≤ c.1 from le_rfl)
    (show c.1 < v.1.1 from by change c.1 < p.1; omega) hc east
  change _ ∧ c.2 ≤ max (c.2-1) p.2 at h'
  omega

/-- The two opposite halves have equal size. When only the east neighbor is
present on the southeast side, its half is connected and strictly east of the center. -/
theorem east_half_connected {s : Shape37} {c : Cell37}
    (hc : c ∈ s) (ht : tree37 s) (conn : (cellGraph s).Connected)
    (east : (c.1+1,c.2) ∈ s) (south : (c.1,c.2-1) ∉ s) :
    let side := s.filter (fun p => c.1 ≤ p.1 ∧ p.2 ≤ c.2 ∧ p ≠ c)
    (cellGraph side).Connected ∧ ∀ p ∈ side, c.1+1 ≤ p.1 := by
  let side := s.filter (fun p => c.1 ≤ p.1 ∧ p.2 ≤ c.2 ∧ p ≠ c)
  have he : (c.1+1,c.2) ∈ side := Finset.mem_filter.mpr
    ⟨east,by dsimp; omega,le_rfl,fun heq => by
      have h := congrArg Prod.fst heq
      dsimp at h
      omega⟩
  have hbound (p : Cell37) (hp : p ∈ side) : c.1+1 ≤ p.1 := by
    obtain ⟨hm,hx,hy,hne⟩ := Finset.mem_filter.mp hp
    by_contra! h
    have e : p.1 = c.1 := by omega
    have pBelow : p.2 < c.2 := lt_of_le_of_ne hy (fun h => hne (Prod.ext e h))
    have hlow : p.2 ≤ c.2-1 := by omega
    have pm : (c.1,p.2) ∈ s := by simpa only [← e, Prod.eta] using hm
    exact south (col_interval ht pm hc hlow (by omega))
  refine ⟨?_,hbound⟩
  let u : ↑(s : Set Cell37) := ⟨(c.1+1,c.2),east⟩
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨(c.1+1,c.2),he⟩,fun p => ?_⟩
  have hps : p.1 ∈ s := (Finset.mem_filter.mp p.2).1
  let v : ↑(s : Set Cell37) := ⟨p.1,hps⟩
  obtain ⟨walk, hw⟩ := conn.exists_isPath u v
  let setSide : Set ↑(s : Set Cell37) := {p | p.1 ∈ side}
  have inside (q : ↑(s : Set Cell37)) (hq : q ∈ walk.support) : q ∈ setSide := by
    have reg := support_rectangle ht hw.isTrail hq
    change (min (c.1+1) p.1.1 ≤ q.1.1 ∧ _) ∧
      (_ ∧ q.1.2 ≤ max c.2 p.1.2) at reg
    have bx := hbound _ p.2
    have byp := (Finset.mem_filter.mp p.2).2.2.1
    change q.1 ∈ side
    refine Finset.mem_filter.mpr ⟨q.2,by omega,by omega,?_⟩
    intro h
    have e := congrArg Prod.fst h
    omega
  let lift : (cellGraph s).induce setSide →g cellGraph side := {
    toFun := fun q => ⟨q.1.1,q.2⟩
    map_rel' := fun h => h }
  exact ⟨(walk.induce setSide inside).map lift⟩

end PolyominoCount
