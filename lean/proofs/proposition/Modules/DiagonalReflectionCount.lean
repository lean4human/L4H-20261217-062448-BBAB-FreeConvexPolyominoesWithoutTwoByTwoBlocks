import DiagonalReflectionGeometry
import RootedTreeCount

namespace PolyominoCount

open SimpleGraph DihedralGroup MulAction

/-- The half of a diagonally symmetric shape at or southeast of its center,
with the center removed. -/
def southeastHalf (s : Shape37) (c : Cell37) : Shape37 :=
  s.filter fun p => c.1 ≤ p.1 ∧ p.2 ≤ c.2 ∧ p ≠ c

private def diagonalShape (c : Cell37) (t : Shape37) : Shape37 :=
  insert c (t ∪ t.image (diag (c.1-c.2)))

private theorem diagonal_of_half {s : Shape37} {c : Cell37}
    (hroot : c ∈ s) (sym : ∀ p ∈ s, diag (c.1-c.2) p ∈ s)
    (region : ∀ p ∈ s, (c.1 ≤ p.1 ∧ p.2 ≤ c.2) ∨ (p.1 ≤ c.1 ∧ c.2 ≤ p.2)) :
    diagonalShape c (southeastHalf s c) = s := by
  let ref := diag (c.1-c.2)
  have rotate_refl (p : Cell37) : ref (ref p) = p := diag_involutive _ p
  have ref_root : ref c = c := Prod.ext (by dsimp [ref,diag]; omega) (by dsimp [ref,diag]; omega)
  ext p
  simp only [diagonalShape,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (rfl | hl | ⟨q,hq,rfl⟩)
    · exact hroot
    · exact (Finset.mem_filter.mp hl).1
    · exact sym q (Finset.mem_filter.mp hq).1
  · intro hp
    by_cases hpc : p = c
    · exact Or.inl hpc
    · right
      rcases region p hp with h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨hp,h.1,h.2,hpc⟩)
      · refine Or.inr ⟨ref p,Finset.mem_filter.mpr ⟨sym _ hp, ?_⟩, rotate_refl p⟩
        refine ⟨by dsimp [ref,diag]; omega,by dsimp [ref,diag]; omega,?_⟩
        intro he
        exact hpc ((rotate_refl p).symm.trans ((congrArg ref he).trans ref_root))

private theorem diagonal_card_from_half (c : Cell37) (t : Shape37)
    (region : ∀ p ∈ t, c.1 ≤ p.1 ∧ p.2 ≤ c.2 ∧ p ≠ c) :
    (diagonalShape c t).card = 2*t.card+1 := by
  let ref := diag (c.1-c.2)
  have reflectBounds (p : Cell37) (hp : p ∈ t.image ref) :
      p.1 ≤ c.1 ∧ c.2 ≤ p.2 ∧ p ≠ c := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hx,hy,hne⟩ := region q hq
    refine ⟨by dsimp [ref,diag]; omega,by dsimp [ref,diag]; omega,?_⟩
    intro he
    have ef : ref c = c := Prod.ext (by dsimp [ref,diag]; omega) (by dsimp [ref,diag]; omega)
    exact hne ((diag_involutive (c.1-c.2)).injective (he.trans ef.symm))
  have disj : Disjoint t (t.image ref) := by
    apply Finset.disjoint_left.mpr
    intro p hp hm
    obtain ⟨h₁,h₂,hne⟩ := region p hp
    obtain ⟨h₃,h₄,_⟩ := reflectBounds p hm
    exact hne (Prod.ext (by omega) (by omega))
  have fresh : c ∉ t ∪ t.image ref := by
    intro hp
    exact (Finset.mem_union.mp hp).elim (fun h => (region c h).2.2 rfl)
      (fun h => (reflectBounds c h).2.2 rfl)
  unfold diagonalShape
  rw [Finset.card_insert_of_notMem fresh, Finset.card_union_of_disjoint disj,
    Finset.card_image_of_injective _ (diag_involutive (c.1-c.2)).injective]
  omega

theorem diagonal_half_card {m : ℕ}
    (a : ↥(fixedBy (Eligible (2*m)) (sr 1 : DihedralGroup 4))) :
    ∃ c ∈ a.1.1, let t := southeastHalf a.1.1 c
      diagonalShape c t = a.1.1 ∧ t.card = m := by
  classical
  obtain ⟨c,hc,hsym,hregion⟩ := diagonal_in_quadrants a
  let t := southeastHalf a.1.1 c
  have eq := diagonal_of_half hc hsym hregion
  have cn := diagonal_card_from_half c t (fun p hp => (Finset.mem_filter.mp hp).2)
  rw [eq] at cn
  have ha : a.1.1 ∈ eligibleShapes (2*m) := a.1.2
  have hsize := (fixed_shape (Finset.mem_filter.mp ha).1).1
  have hcount : t.card = m := by
    change a.1.1.card = 2*m+1 at hsize
    change a.1.1.card = 2*t.card+1 at cn
    omega
  exact ⟨c,hc,eq,hcount⟩

def flipY (p : Cell37) : Cell37 := (p.1,-p.2)

theorem flipY_inverse : Function.Involutive flipY := by
  intro p
  simp [flipY]

private theorem flipY_adj (p q : Cell37) : latticeAdj (flipY p) (flipY q) ↔ latticeAdj p q := by
  simp only [flipY,latticeAdj]
  constructor <;> intro h <;> rcases h with h | h | h | h <;> omega

noncomputable def flipY_iso (s : Shape37) : cellGraph s ≃g cellGraph (s.image flipY) where
  toEquiv := Equiv.ofBijective (fun p => ⟨flipY p.1,Finset.mem_image_of_mem _ p.2⟩) (by
    constructor
    · exact fun p q h => Subtype.ext (flipY_inverse.injective (congrArg Subtype.val h))
    · intro a
      obtain ⟨p,hp,he⟩ := Finset.mem_image.mp a.2
      exact ⟨⟨p,hp⟩,Subtype.ext he⟩)
  map_rel_iff' := flipY_adj _ _

theorem flipY_tree {s : Shape37} (ht : tree37 s) : tree37 (s.image flipY) := by
  have eq : s.image flipY = F37 (R37 (R37 s)) := by
    unfold F37 R37
    rw [Finset.image_image,Finset.image_image]
    congr 1
    funext p
    ext <;> simp [flipY,reflect37,turn37]
  rw [eq]
  exact tree_reflect (tree_turn (tree_turn ht))

def rootEastHalf (c : Cell37) (t : Shape37) : Shape37 :=
  translate37 (-c.1-1,c.2) (t.image flipY)

def atEastHalf (c : Cell37) (t : Shape37) : Shape37 :=
  translate37 (c.1+1,c.2) (t.image flipY)

theorem rootEastHalf_mem (c p : Cell37) (t : Shape37) :
    p ∈ rootEastHalf c t ↔ (p.1+c.1+1,c.2-p.2) ∈ t := by
  simp only [rootEastHalf,translate37,Finset.image_image,Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨q,hq,rfl⟩
    have e : ((move37 (-c.1-1,c.2) (flipY q)).1+c.1+1,
        c.2-(move37 (-c.1-1,c.2) (flipY q)).2) = q :=
      Prod.ext (by dsimp [move37,flipY]; omega) (by dsimp [move37,flipY]; omega)
    rwa [e]
  · intro hp
    exact ⟨_,hp,Prod.ext (by dsimp [move37,flipY]; omega) (by dsimp [move37,flipY]; omega)⟩

theorem atEastHalf_mem (c p : Cell37) (t : Shape37) :
    p ∈ atEastHalf c t ↔ (p.1-c.1-1,c.2-p.2) ∈ t := by
  simp only [atEastHalf,translate37,Finset.image_image,Finset.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨q,hq,rfl⟩
    have e : ((move37 (c.1+1,c.2) (flipY q)).1-c.1-1,
        c.2-(move37 (c.1+1,c.2) (flipY q)).2) = q :=
      Prod.ext (by dsimp [move37,flipY]; omega) (by dsimp [move37,flipY]; omega)
    rwa [e]
  · intro hp
    exact ⟨_,hp,Prod.ext (by dsimp [move37,flipY]; omega) (by dsimp [move37,flipY]; omega)⟩

theorem unroot_east (c : Cell37) (t : Shape37) : atEastHalf c (rootEastHalf c t) = t := by
  ext p
  rw [atEastHalf_mem,rootEastHalf_mem]
  have e : ((p.1-c.1-1,c.2-p.2).1+c.1+1,c.2-(p.1-c.1-1,c.2-p.2).2) = p :=
    Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [e]

theorem root_east (c : Cell37) (t : Shape37) : rootEastHalf c (atEastHalf c t) = t := by
  ext p
  rw [rootEastHalf_mem,atEastHalf_mem]
  have e : ((p.1+c.1+1,c.2-p.2).1-c.1-1,c.2-(p.1+c.1+1,c.2-p.2).2) = p :=
    Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [e]

private noncomputable def rootedOfEast (k : ℕ) (s : Shape37) (c : Cell37)
    (hs : (southeastHalf s c).card = k+1) (hr : c ∈ s) (ht : tree37 s)
    (conn : (cellGraph s).Connected)
    (regions : ∀ p ∈ s, (c.1 ≤ p.1 ∧ p.2 ≤ c.2) ∨ (p.1 ≤ c.1 ∧ c.2 ≤ p.2))
    (east : (c.1+1,c.2) ∈ s) (south : (c.1,c.2-1) ∉ s) : RootedNE k := by
  let t := southeastHalf s c
  obtain ⟨cconn,cbound⟩ := east_half_connected hr ht conn east south
  have eq : t = s.filter (fun p => c.1+1 ≤ p.1) := by
    ext p
    constructor
    · intro hp
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,cbound p hp⟩
    · intro hp
      obtain ⟨hps,hx⟩ := Finset.mem_filter.mp hp
      have hy : p.2 ≤ c.2 := by
        rcases regions p hps with h | h <;> omega
      refine Finset.mem_filter.mpr ⟨hps,by omega,hy,?_⟩
      intro he
      have e := congrArg Prod.fst he
      omega
  have tTree : tree37 t := by rw [eq]; exact tree_filter_east ht _
  have e_mem : (c.1+1,c.2) ∈ t := by
    rw [eq]
    exact Finset.mem_filter.mpr ⟨east,le_rfl⟩
  refine rootedFromShape k (rootEastHalf c t) ?_
    (tree_translate (flipY_tree tTree) _)
    (translate_connected ((flipY_iso t).isTree_iff.mp ⟨cconn,cellGraph_acyclic tTree⟩).connected _) ?_ ?_
  · rw [rootEastHalf,translate37,Finset.card_image_of_injective _ (move_injective _),
      Finset.card_image_of_injective _ flipY_inverse.injective]
    exact hs
  · rw [rootEastHalf_mem]
    simpa using e_mem
  · intro p hp
    rw [rootEastHalf_mem] at hp
    have pBound := cbound _ hp
    have pSide := (Finset.mem_filter.mp hp).2.2.1
    dsimp at pBound pSide
    omega

private theorem diagonal_mem (c : Cell37) (t : Shape37) (p : Cell37) :
    p ∈ diagonalShape c t ↔ p = c ∨ p ∈ t ∨ diag (c.1-c.2) p ∈ t := by
  simp only [diagonalShape,Finset.mem_insert,Finset.mem_union,Finset.mem_image]
  have h : (∃ q ∈ t, diag (c.1-c.2) q = p) ↔ diag (c.1-c.2) p ∈ t := by
    constructor
    · rintro ⟨q,hq,rfl⟩
      rwa [diag_involutive (c.1-c.2) q]
    · exact fun hp => ⟨_,hp,diag_involutive _ _⟩
  rw [h]

private theorem diagonal_closed (c : Cell37) (t : Shape37) :
    ∀ p ∈ diagonalShape c t, diag (c.1-c.2) p ∈ diagonalShape c t := by
  intro p hp
  rw [diagonal_mem] at hp ⊢
  rcases hp with rfl | hp | hp
  · exact Or.inl (Prod.ext (by dsimp [diag]; omega) (by dsimp [diag]; omega))
  · exact Or.inr (Or.inr ((diag_involutive (c.1-c.2) p).symm ▸ hp))
  · exact Or.inr (Or.inl hp)

private theorem southeast_extract (c : Cell37) (t : Shape37)
    (region : ∀ p ∈ t, c.1 ≤ p.1 ∧ p.2 ≤ c.2 ∧ p ≠ c) :
    southeastHalf (diagonalShape c t) c = t := by
  ext p
  simp only [southeastHalf,Finset.mem_filter,diagonal_mem]
  constructor
  · rintro ⟨(rfl | hp | hm),hx,hy,hne⟩
    · exact (hne rfl).elim
    · exact hp
    · have hh := region _ hm
      dsimp [diag] at hh
      exact (hne (Prod.ext (by omega) (by omega))).elim
  · exact fun hp => ⟨Or.inr (Or.inl hp),region p hp⟩

theorem diag_image_tree {s : Shape37} (ht : tree37 s) (d : ℤ) :
    tree37 (s.image (diag d)) := by
  have mem (p : Cell37) : p ∈ s.image (diag d) ↔ diag d p ∈ s := by
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨q,hq,rfl⟩
      rwa [diag_involutive d q]
    · exact fun hp => ⟨_,hp,diag_involutive d p⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp q hq he hl
    rw [mem] at hp hq ⊢
    have h := ht.2.1 (diag d p) hp (diag d q) hq (by dsimp [diag]; omega) (by dsimp [diag]; omega)
    have eq : diag d (p.1,p.2+1) = ((diag d p).1+1,(diag d p).2) :=
      Prod.ext (by dsimp [diag]; omega) rfl
    rwa [eq]
  · intro p hp q hq he hl
    rw [mem] at hp hq ⊢
    have h := ht.1 (diag d p) hp (diag d q) hq (by dsimp [diag]; omega) (by dsimp [diag]; omega)
    have eq : diag d (p.1+1,p.2) = ((diag d p).1,(diag d p).2+1) :=
      Prod.ext rfl (by dsimp [diag]; omega)
    rwa [eq]
  · intro p hp he hn hd
    rw [mem] at hp he hn hd
    have x : diag d (p.1+1,p.2) = ((diag d p).1,(diag d p).2+1) :=
      Prod.ext rfl (by dsimp [diag]; omega)
    have y : diag d (p.1,p.2+1) = ((diag d p).1+1,(diag d p).2) :=
      Prod.ext (by dsimp [diag]; omega) rfl
    have xy : diag d (p.1+1,p.2+1) = ((diag d p).1+1,(diag d p).2+1) :=
      Prod.ext (by dsimp [diag]; omega) (by dsimp [diag]; omega)
    rw [x] at he
    rw [y] at hn
    rw [xy] at hd
    exact ht.2.2 (diag d p) hp hn he hd

private theorem diagonalAdj (a : ℤ) (p q : Cell37) :
    latticeAdj (diag a p) (diag a q) ↔ latticeAdj p q := by
  simp only [diag,latticeAdj]
  constructor <;> intro h <;> rcases h with h | h | h | h <;> omega

theorem diag_image_connected {s : Shape37} (conn : (cellGraph s).Connected) (d : ℤ) :
    (cellGraph (s.image (diag d))).Connected := by
  let map : cellGraph s →g cellGraph (s.image (diag d)) := {
    toFun := fun p => ⟨diag d p.1,Finset.mem_image_of_mem _ p.2⟩
    map_rel' := fun h => (diagonalAdj d _ _).mpr h }
  apply conn.map map
  intro p
  obtain ⟨q,hq,e⟩ := Finset.mem_image.mp p.2
  exact ⟨⟨q,hq⟩,Subtype.ext e⟩

theorem share_cell_connected {s t : Shape37} {c : Cell37}
    (hs : (cellGraph s).Connected) (ht : (cellGraph t).Connected) (hc : c ∈ s) (hd : c ∈ t) :
    (cellGraph (s ∪ t)).Connected := by
  let leS : cellGraph s →g cellGraph (s ∪ t) := {
    toFun := fun p => ⟨p.1,Finset.mem_union_left _ p.2⟩
    map_rel' := fun h => h }
  let leT : cellGraph t →g cellGraph (s ∪ t) := {
    toFun := fun p => ⟨p.1,Finset.mem_union_right _ p.2⟩
    map_rel' := fun h => h }
  refine (connected_iff_exists_forall_reachable _).mpr ⟨leS ⟨c,hc⟩,fun p => ?_⟩
  rcases Finset.mem_union.mp p.2 with hp | hp
  · exact (hs.preconnected ⟨c,hc⟩ ⟨p.1,hp⟩).map leS
  · exact (ht.preconnected ⟨c,hd⟩ ⟨p.1,hp⟩).map leT

private theorem east_and_mirror_tree {s t : Shape37} {c : Cell37}
    (hs : tree37 s) (ht : tree37 t) (hc : c ∈ s) (hd : c ∈ t)
    (regionS : ∀ p ∈ s, p = c ∨ (c.1 < p.1 ∧ p.2 ≤ c.2))
    (regionT : ∀ p ∈ t, p = c ∨ (p.1 ≤ c.1 ∧ c.2 < p.2)) :
    tree37 (s ∪ t) := by
  have lft (p : Cell37) (hp : p ∈ s ∪ t) (hx : p.1 ≤ c.1) : p ∈ t := by
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases regionS p hp with rfl | hv
      · exact hd
      · omega
    · exact hp
  have rgt (p : Cell37) (hp : p ∈ s ∪ t) (hx : c.1 < p.1) : p ∈ s := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hp
    · rcases regionT p hp with rfl | hv <;> omega
  have below (p : Cell37) (hp : p ∈ s ∪ t) (hy : p.2 ≤ c.2) : p ∈ s := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hp
    · rcases regionT p hp with rfl | hv
      · exact hc
      · omega
  have above (p : Cell37) (hp : p ∈ s ∪ t) (hy : c.2 < p.2) : p ∈ t := by
    rcases Finset.mem_union.mp hp with hp | hp
    · rcases regionS p hp with rfl | hv <;> omega
    · exact hp
  refine ⟨?_,?_,?_⟩
  · intro p hp q hq he hl
    by_cases h : p.1 ≤ c.1
    · exact Finset.mem_union_right _ (ht.1 p (lft p hp h) q (lft q hq (by omega)) he hl)
    · exact Finset.mem_union_left _ (hs.1 p (rgt p hp (by omega)) q (rgt q hq (by omega)) he hl)
  · intro p hp q hq he hl
    by_cases h : p.2 ≤ c.2
    · exact Finset.mem_union_left _ (hs.2.1 p (below p hp h) q (below q hq (by omega)) he hl)
    · exact Finset.mem_union_right _ (ht.2.1 p (above p hp (by omega)) q (above q hq (by omega)) he hl)
  · intro p hp he hn hne
    by_cases hx : p.1 < c.1
    · exact ht.2.2 p (lft p hp (by omega)) (lft _ he (by dsimp; omega)) (lft _ hn (by dsimp; omega))
        (lft _ hne (by dsimp; omega))
    · by_cases hx' : c.1 < p.1
      · exact hs.2.2 p (rgt p hp hx') (rgt _ he (by dsimp; omega)) (rgt _ hn (by dsimp; omega))
          (rgt _ hne (by dsimp; omega))
      · have hb := regionT p (lft p hp (by omega))
        have hu := regionS (p.1+1,p.2+1) (rgt _ hne (by dsimp; omega))
        rcases hb with e | h <;> rcases hu with e' | h'
        · have ey := congrArg Prod.snd e
          have ey' := congrArg Prod.snd e'
          dsimp at ey'
          omega
        · have ey := congrArg Prod.snd e
          dsimp at h'
          omega
        · have ex := congrArg Prod.fst e'
          dsimp at ex
          omega
        · dsimp at h'
          omega

private abbrev DiagFixed (k : ℕ) := ↥(fixedBy (Eligible k) (sr 1 : DihedralGroup 4))

theorem swap_translate (d : Cell37) (s : Shape37) :
    symShape (sr 1) (translate37 d s) = translate37 (d.2,d.1) (symShape (sr 1) s) := by
  unfold symShape translate37
  rw [Finset.image_image,Finset.image_image]
  congr 1
  funext p
  change (-(-(move37 d p).2), (move37 d p).1) =
    move37 (d.2,d.1) (-(-p.2), p.1)
  simp [move37]

private noncomputable def normalizedDiagonal (k : ℕ) (s : Shape37) (d : ℤ)
    (hcard : s.card = k+1) (conn : (cellGraph s).Connected) (ht : tree37 s)
    (hsym : ∀ p ∈ s, diag d p ∈ s) : DiagFixed k := by
  classical
  let shape : Eligible k := ⟨norm37 s,Finset.mem_filter.mpr
    ⟨norm_mem_fixed_of_tree k hcard ⟨conn,cellGraph_acyclic ht⟩, tree_translate ht _⟩⟩
  refine ⟨shape,show (sr 1 : DihedralGroup 4) • shape = shape from Subtype.ext ?_⟩
  change norm37 (symShape (sr 1) (translate37 (offset37 s) s)) = norm37 s
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  have hsymShape : (symShape (sr 1) s).Nonempty := hn.image _
  rw [swap_translate,norm_translate _ hsymShape]
  have he : translate37 (d,-d) (symShape (sr 1) s) = s := by
    have hm : translate37 (d,-d) (symShape (sr 1) s) = s.image (diag d) := by
      unfold translate37 symShape
      rw [Finset.image_image]
      congr 1
      funext p
      change move37 (d,-d) (-(-p.2),p.1) = diag d p
      exact Prod.ext (by simp [diag,move37,add_comm]) (by simp [diag,move37,sub_eq_add_neg])
    rw [hm]
    ext p
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact hsym q hq
    · exact fun hp => Finset.mem_image.mpr ⟨_,hsym p hp,diag_involutive d p⟩
  exact (norm_translate (d,-d) hsymShape).symm.trans (congrArg norm37 he)

private theorem diagonal_expand (c : Cell37) (t : Shape37) :
    diagonalShape c t = insert c t ∪ (insert c t).image (diag (c.1-c.2)) := by
  have e : diag (c.1-c.2) c = c := Prod.ext (by dsimp [diag]; omega) (by dsimp [diag]; omega)
  simp only [diagonalShape,Finset.image_insert,e, Finset.insert_union,Finset.union_insert,
    Finset.insert_idem]

private theorem diag_assemble {c : Cell37} {t : Shape37}
    (ht : tree37 (insert c t)) (hc : (cellGraph (insert c t)).Connected)
    (region : ∀ p ∈ t, c.1 < p.1 ∧ p.2 ≤ c.2) :
    tree37 (diagonalShape c t) ∧ (cellGraph (diagonalShape c t)).Connected := by
  rw [diagonal_expand]
  let s := insert c t
  let f := diag (c.1-c.2)
  have hroot : c ∈ s := Finset.mem_insert_self _ _
  have eq : f c = c := Prod.ext (by dsimp [f,diag]; omega) (by dsimp [f,diag]; omega)
  have hmirror : c ∈ s.image f := Finset.mem_image.mpr ⟨c,hroot,eq⟩
  have regS (p : Cell37) (hp : p ∈ s) : p = c ∨ c.1 < p.1 ∧ p.2 ≤ c.2 :=
    (Finset.mem_insert.mp hp).imp_right (region p)
  have regT (p : Cell37) (hp : p ∈ s.image f) : p = c ∨ p.1 ≤ c.1 ∧ c.2 < p.2 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    rcases regS q hq with rfl | h
    · exact Or.inl eq
    · right
      dsimp [f,diag]
      omega
  exact ⟨east_and_mirror_tree ht (diag_image_tree ht _) hroot hmirror regS regT,
    share_cell_connected hc (diag_image_connected hc _) hroot hmirror⟩

private def eastShape (s : Shape37) : Shape37 := diagonalShape (0,0) (atEastHalf (0,0) s)

private theorem east_half_region {k : ℕ} (a : RootedNE k) (p : Cell37)
    (hp : p ∈ atEastHalf (0,0) a.1.1) : 0 < p.1 ∧ p.2 ≤ 0 := by
  rw [atEastHalf_mem] at hp
  have h := (rooted_shape_facts a).2.2.2 _ hp
  dsimp at h
  omega

private theorem east_shape_facts {k : ℕ} (a : RootedNE k) :
    (eastShape a.1.1).card = 2*(k+1)+1 ∧ tree37 (eastShape a.1.1) ∧
      (cellGraph (eastShape a.1.1)).Connected := by
  let t := atEastHalf (0,0) a.1.1
  have card : t.card = k+1 := by
    change ((a.1.1.image flipY).image (move37 ((0 : ℤ)+1,0))).card = _
    rw [Finset.card_image_of_injective _ (move_injective _),
      Finset.card_image_of_injective _ flipY_inverse.injective]
    exact (rooted_shape_facts a).1
  have eq : insert (0,0) t = (growEast a.1.1).image flipY := by
    change insert (0,0) (translate37 (1,0) (a.1.1.image flipY)) =
      (insert (0,0) (translate37 (1,0) a.1.1)).image flipY
    rw [Finset.image_insert]
    congr 1
    unfold translate37
    rw [Finset.image_image,Finset.image_image]
    congr 1
    funext p
    ext <;> simp [move37,flipY]
  have plusFacts := rooted_shape_facts (rootedGrowEast k a)
  have ht : tree37 (insert (0,0) t) := by rw [eq]; exact flipY_tree plusFacts.2.2.1
  have hc : (cellGraph (insert (0,0) t)).Connected := by
    rw [eq]
    exact ((flipY_iso _).isTree_iff.mp
      ⟨plusFacts.2.1,cellGraph_acyclic plusFacts.2.2.1⟩).connected
  obtain ⟨hs,hconn⟩ := diag_assemble ht hc (east_half_region a)
  have size := diagonal_card_from_half (0,0) t (fun p hp => by
    have h := east_half_region a p hp
    refine ⟨by dsimp; omega,h.2,?_⟩
    intro he
    have e := congrArg Prod.fst he
    omega)
  exact ⟨size.trans (by rw [card]),hs,hconn⟩

private noncomputable def eastDiagonal {k : ℕ} (a : RootedNE k) : DiagFixed (2*(k+1)) := by
  obtain ⟨card,ht,conn⟩ := east_shape_facts a
  exact normalizedDiagonal (2*(k+1)) (eastShape a.1.1) 0 card conn ht
    (diagonal_closed (0,0) _)

theorem mem_translate (d p : Cell37) (s : Shape37) :
    p ∈ translate37 d s ↔ (p.1-d.1,p.2-d.2) ∈ s := by
  simp only [translate37,Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    have eq : ((move37 d q).1-d.1,(move37 d q).2-d.2) = q :=
      Prod.ext (by dsimp [move37]; omega) (by dsimp [move37]; omega)
    rwa [eq]
  · intro hp
    exact ⟨_,hp,Prod.ext (by dsimp [move37]; omega) (by dsimp [move37]; omega)⟩

private theorem centered_diagonal (c : Cell37) (s : Shape37) :
    diagonalShape c (atEastHalf c s) = translate37 c (eastShape s) := by
  ext p
  simp only [eastShape, mem_translate, diagonal_mem, atEastHalf_mem]
  have hroot : p = c ↔ (p.1-c.1,p.2-c.2) = (0,0) := by
    constructor
    · rintro rfl
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · intro e
      have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      dsimp at ex ey
      exact Prod.ext (by omega) (by omega)
  have eastEq : (p.1-c.1-1,c.2-p.2) =
       ((p.1-c.1,p.2-c.2).1-(0 : ℤ)-1,(0 : ℤ)-(p.1-c.1,p.2-c.2).2) :=
    Prod.ext (by dsimp; omega) (by dsimp; omega)
  have westEq : ((diag (c.1-c.2) p).1-c.1-1,c.2-(diag (c.1-c.2) p).2) =
       ((diag (0-0) (p.1-c.1,p.2-c.2)).1-(0 : ℤ)-1,
        (0 : ℤ)-(diag (0-0) (p.1-c.1,p.2-c.2)).2) :=
    Prod.ext (by dsimp [diag]; omega) (by dsimp [diag]; omega)
  rw [hroot,eastEq,westEq]

private def CenteredDiagonal (s : Shape37) : Prop :=
  (0,0) ∈ s ∧ symShape (sr 1) s = s ∧ ∀ p ∈ s, p.1 = p.2 → p = (0,0)

private theorem center_of_constructed_shape (t : Shape37)
    (region : ∀ p ∈ t, 0 ≤ p.1 ∧ p.2 ≤ 0 ∧ p ≠ (0,0)) :
    CenteredDiagonal (diagonalShape (0,0) t) := by
  let s := diagonalShape (0,0) t
  refine ⟨Finset.mem_insert_self _ _,?_,?_⟩
  · have he : symShape (sr 1) s = s.image (diag 0) := by
      unfold symShape
      congr 1
      funext p
      change (-(-p.2),p.1) = diag 0 p
      simp [diag]
    rw [he]
    ext p
    constructor
    · rintro hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact diagonal_closed (0,0) t q hq
    · exact fun hp => Finset.mem_image.mpr
        ⟨diag 0 p,diagonal_closed (0,0) t p hp,diag_involutive 0 p⟩
  · intro p hp h
    rw [diagonal_mem] at hp
    rcases hp with e | e | e
    · exact e
    · obtain ⟨hx, hy, _⟩ := region _ e
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · obtain ⟨hx, hy, _⟩ := region _ e
      dsimp [diag] at hx hy
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)

theorem translate_eq_implies_first_equal (s : Shape37) (hn : s.Nonempty) (a b : Cell37)
    (he : translate37 a s = translate37 b s) : a.1 = b.1 := by
  let x := (s.image Prod.fst).min' (hn.image _)
  obtain ⟨p,hp,hpx⟩ := Finset.mem_image.mp (show x ∈ s.image Prod.fst from Finset.min'_mem _ _)
  have bound (q : Cell37) (hq : q ∈ s) : x ≤ q.1 :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq)
  have pA : move37 a p ∈ translate37 b s := he ▸ Finset.mem_image_of_mem (move37 a) hp
  have pB : move37 b p ∈ translate37 a s := he.symm ▸ Finset.mem_image_of_mem (move37 b) hp
  have ha := bound _ ((mem_translate b _ s).mp pA)
  have hb := bound _ ((mem_translate a _ s).mp pB)
  dsimp [move37] at ha hb
  omega

private theorem norm_inj_on_centered {s t : Shape37}
    (hs : CenteredDiagonal s) (ht : CenteredDiagonal t) (he : norm37 s = norm37 t) : s = t := by
  have hn : s.Nonempty := ⟨(0,0),hs.1⟩
  obtain ⟨d,hd⟩ := (norm_equal_iff_translation hn).mp he
  have hd' : translate37 (d.2,d.1) s = t := by
    calc
      translate37 (d.2,d.1) s = symShape (sr 1) (translate37 d s) := by
        rw [swap_translate,hs.2.1]
      _ = t := hd ▸ ht.2.1
  have dx : d.1 = d.2 := translate_eq_implies_first_equal s hn _ _ (hd.trans hd'.symm)
  have hdMem : d ∈ t := by
    rw [← hd,mem_translate]
    have eq : (d.1-d.1,d.2-d.2) = (0,0) := by simp
    rw [eq]
    exact hs.1
  have hzero := ht.2.2 d hdMem dx
  rw [hzero] at hd
  have hi : move37 (0,0) = id := by funext p; simp [move37]
  simpa [translate37,hi] using hd

private theorem east_centered {k : ℕ} (a : RootedNE k) : CenteredDiagonal (eastShape a.1.1) := by
  apply center_of_constructed_shape
  intro p hp
  obtain ⟨hx,hy⟩ := east_half_region a p hp
  exact ⟨by omega,hy,fun h => by
    have he := congrArg Prod.fst h
    omega⟩

theorem east_diagonal_injective (k : ℕ) : Function.Injective (eastDiagonal (k := k)) := by
  intro a b e
  have heq : norm37 (eastShape a.1.1) = norm37 (eastShape b.1.1) :=
    congrArg (fun s : DiagFixed (2*(k+1)) => s.1.1) e
  have es := norm_inj_on_centered (east_centered a) (east_centered b) heq
  have extract (a : RootedNE k) : southeastHalf (eastShape a.1.1) (0,0) =
      atEastHalf (0,0) a.1.1 := by
    apply southeast_extract
    intro p hp
    obtain ⟨hx,hy⟩ := east_half_region a p hp
    exact ⟨by omega,hy,fun h => by
      have he := congrArg Prod.fst h
      omega⟩
  have ht := congrArg (fun s => southeastHalf s (0,0)) es
  rw [extract a,extract b] at ht
  have hroot := congrArg (rootEastHalf (0,0)) ht
  rw [root_east,root_east] at hroot
  exact Subtype.ext (Subtype.ext hroot)

private theorem east_norm_form {k : ℕ} (s : Shape37) (c : Cell37)
    (card : (southeastHalf s c).card = k+1) (hr : c ∈ s) (ht : tree37 s)
    (conn : (cellGraph s).Connected)
    (regions : ∀ p ∈ s, (c.1 ≤ p.1 ∧ p.2 ≤ c.2) ∨ (p.1 ≤ c.1 ∧ c.2 ≤ p.2))
    (stable : ∀ p ∈ s, diag (c.1-c.2) p ∈ s)
    (he : (c.1+1,c.2) ∈ s) (hn : (c.1,c.2-1) ∉ s) :
    norm37 (eastShape (rootedOfEast k s c card hr ht conn regions he hn).1.1) = norm37 s := by
  let rooted := rootedOfEast k s c card hr ht conn regions he hn
  let t := southeastHalf s c
  have eq : rooted.1.1 = rootEastHalf c t := rfl
  have heq : translate37 c (eastShape rooted.1.1) = s := by
    rw [← centered_diagonal,eq,unroot_east,diagonal_of_half hr stable regions]
  have hnon : (eastShape rooted.1.1).Nonempty := ⟨(0,0),(east_centered rooted).1⟩
  exact (norm_translate c hnon).symm.trans (congrArg norm37 heq)

private def anti (p : Cell37) : Cell37 := (-p.2,-p.1)

private theorem anti_involutive : Function.Involutive anti := by
  intro p
  simp [anti]

private theorem anti_mem (s : Shape37) (p : Cell37) :
    p ∈ s.image anti ↔ anti p ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rwa [anti_involutive q]
  · exact fun hp => ⟨_,hp,anti_involutive p⟩

private theorem anti_adj (p q : Cell37) :
    latticeAdj (anti p) (anti q) ↔ latticeAdj p q := by
  simp only [anti,latticeAdj]
  constructor <;> intro h <;> rcases h with h | h | h | h <;> omega

private theorem anti_tree {s : Shape37} (ht : tree37 s) : tree37 (s.image anti) := by
  have e : s.image anti = R37 (F37 s) := by
    unfold R37 F37 anti
    rw [Finset.image_image]
    rfl
  rw [e]
  exact tree_turn (tree_reflect ht)

private theorem anti_connected {s : Shape37} (hc : (cellGraph s).Connected) :
    (cellGraph (s.image anti)).Connected := by
  let map : cellGraph s →g cellGraph (s.image anti) := {
    toFun := fun p => ⟨anti p.1,Finset.mem_image_of_mem _ p.2⟩
    map_rel' := fun h => (anti_adj _ _).mpr h }
  apply hc.map map
  intro q
  obtain ⟨p,hp,e⟩ := Finset.mem_image.mp q.2
  exact ⟨⟨p,hp⟩,Subtype.ext e⟩

private theorem anti_diag (c p : Cell37) :
    anti (diag (c.1-c.2) p) = diag ((anti c).1-(anti c).2) (anti p) := by
  ext <;> dsimp [anti,diag] <;> omega

private theorem anti_centered {s : Shape37} (hs : CenteredDiagonal s) :
    CenteredDiagonal (s.image anti) := by
  have anti0 : anti (0,0) = (0,0) := by simp [anti]
  refine ⟨(anti_mem _ _).mpr (by rw [anti0]; exact hs.1),?_,?_⟩
  · have eq : symShape (sr 1) (s.image anti) = (symShape (sr 1) s).image anti := by
      unfold symShape
      rw [Finset.image_image,Finset.image_image]
      congr 1
      funext p
      change (-(-((anti p).2)), (anti p).1) = anti (-(-p.2),p.1)
      simp [anti]
    rwa [hs.2.1] at eq
  · intro p hp e
    have hm : anti p ∈ s := (anti_mem s p).mp hp
    have hdiag : (anti p).1 = (anti p).2 := by dsimp [anti]; omega
    exact anti_involutive.injective ((hs.2.2 _ hm hdiag).trans anti0.symm)

private theorem anti_translate (d : Cell37) (s : Shape37) :
    (translate37 d s).image anti = translate37 (anti d) (s.image anti) := by
  unfold translate37
  rw [Finset.image_image,Finset.image_image]
  congr 1
  funext p
  ext <;> simp [anti,move37,add_comm]

private theorem anti_norm {s t : Shape37} (hn : s.Nonempty) (h : norm37 s = norm37 t) :
    norm37 (s.image anti) = norm37 (t.image anti) := by
  obtain ⟨d,e⟩ := (norm_equal_iff_translation hn).mp h
  exact (norm_equal_iff_translation (hn.image _)).mpr ⟨anti d, by rw [← anti_translate,e]⟩

private noncomputable def southDiagonal {k : ℕ} (a : RootedNE k) : DiagFixed (2*(k+1)) := by
  let s := eastShape a.1.1
  obtain ⟨card,ht,conn⟩ := east_shape_facts a
  refine normalizedDiagonal (2*(k+1)) (s.image anti) 0 ?_
    (anti_connected conn) (anti_tree ht) ?_
  · rw [Finset.card_image_of_injective _ anti_involutive.injective,card]
  · intro p hp
    rw [anti_mem] at hp ⊢
    have stable : diag 0 (anti p) ∈ s := diagonal_closed (0,0) _ _ hp
    have eq : anti (diag 0 p) = diag 0 (anti p) := by ext <;> simp [diag,anti]
    rwa [eq]

private theorem southeast_anti (s : Shape37) (c : Cell37) :
    southeastHalf (s.image anti) (anti c) = (southeastHalf s c).image anti := by
  ext p
  rw [anti_mem]
  simp only [southeastHalf,Finset.mem_filter,anti_mem]
  have e : p ≠ anti c ↔ anti p ≠ c := by
    constructor
    · intro hn he
      exact hn (anti_involutive.injective (he.trans (anti_involutive c).symm))
    · intro hn he
      exact hn ((congrArg anti he).trans (anti_involutive c))
  rw [e]
  simp only [anti]
  constructor <;> rintro ⟨hm,hx,hy,hn⟩ <;> exact ⟨hm,by omega,by omega,hn⟩

private theorem anti_shape_involutive (s : Shape37) : (s.image anti).image anti = s := by
  ext p
  rw [anti_mem,anti_mem,anti_involutive p]

private theorem south_norm_form {k : ℕ} (s : Shape37) (c : Cell37)
    (card : (southeastHalf s c).card = k+1) (hr : c ∈ s) (ht : tree37 s)
    (conn : (cellGraph s).Connected)
    (regions : ∀ p ∈ s, (c.1 ≤ p.1 ∧ p.2 ≤ c.2) ∨ (p.1 ≤ c.1 ∧ c.2 ≤ p.2))
    (stable : ∀ p ∈ s, diag (c.1-c.2) p ∈ s)
    (he : (c.1+1,c.2) ∉ s) (hn : (c.1,c.2-1) ∈ s) :
    ∃ a : RootedNE k, norm37 ((eastShape a.1.1).image anti) = norm37 s := by
  let t := s.image anti
  let d := anti c
  have hc : d ∈ t := Finset.mem_image_of_mem _ hr
  have ccard : (southeastHalf t d).card = k+1 := by
    change (southeastHalf (s.image anti) (anti c)).card = _
    rw [southeast_anti,Finset.card_image_of_injective _ anti_involutive.injective,card]
  have cregions (p : Cell37) (hp : p ∈ t) :
      (d.1 ≤ p.1 ∧ p.2 ≤ d.2) ∨ (p.1 ≤ d.1 ∧ d.2 ≤ p.2) := by
    have h := regions _ ((anti_mem s p).mp hp)
    dsimp [d,anti] at *
    omega
  have cstable (p : Cell37) (hp : p ∈ t) : diag (d.1-d.2) p ∈ t := by
    apply (anti_mem s _).mpr
    have h := anti_diag d p
    rw [show anti d = c from anti_involutive _] at h
    rw [h]
    exact stable _ ((anti_mem s p).mp hp)
  have ce : (d.1+1,d.2) ∈ t := by
    apply (anti_mem s _).mpr
    have e : anti (d.1+1,d.2) = (c.1,c.2-1) :=
      Prod.ext (by dsimp [anti,d]; omega) (by dsimp [anti,d]; omega)
    rwa [e]
  have cn : (d.1,d.2-1) ∉ t := by
    intro h
    have hm := (anti_mem s _).mp h
    have e : anti (d.1,d.2-1) = (c.1+1,c.2) :=
      Prod.ext (by dsimp [anti,d]; omega) (by dsimp [anti,d]; omega)
    rw [e] at hm
    exact he hm
  let a := rootedOfEast k t d ccard hc (anti_tree ht) (anti_connected conn) cregions ce cn
  have orig := east_norm_form t d ccard hc (anti_tree ht) (anti_connected conn)
      cregions cstable ce cn
  have hx : (eastShape a.1.1).Nonempty := ⟨(0,0),(east_centered a).1⟩
  have heq := anti_norm hx orig
  change norm37 ((eastShape a.1.1).image anti) = norm37 ((s.image anti).image anti) at heq
  rw [anti_shape_involutive] at heq
  exact ⟨a,heq⟩

private theorem east_child_membership {k : ℕ} (a : RootedNE k) :
    (1,0) ∈ eastShape a.1.1 ∧ (0,-1) ∉ eastShape a.1.1 := by
  refine ⟨?_,?_⟩
  · unfold eastShape
    rw [diagonal_mem]
    right; left
    rw [atEastHalf_mem]
    simpa using a.2
  · intro hp
    change (0,-1) ∈ diagonalShape (0,0) _ at hp
    rw [diagonal_mem] at hp
    rcases hp with h | hp | hp
    · have e := congrArg Prod.snd h
      omega
    · have h := (east_half_region a _ hp).1
      omega
    · have h := (east_half_region a _ hp).1
      dsimp [diag] at h
      omega

private theorem south_child_membership {k : ℕ} (a : RootedNE k) :
    (1,0) ∉ (eastShape a.1.1).image anti ∧ (0,-1) ∈ (eastShape a.1.1).image anti := by
  rw [anti_mem,anti_mem]
  exact ⟨(east_child_membership a).2,(east_child_membership a).1⟩

private def fourArms (a b : ℕ) : Shape37 :=
  rootArms a a ∪ (rootArms b b).image anti

private theorem mem_four (a b : ℕ) (p : Cell37) :
    p ∈ fourArms a b ↔
      (p.2 = 0 ∧ -(b : ℤ) ≤ p.1 ∧ p.1 ≤ a) ∨
      (p.1 = 0 ∧ -(b : ℤ) ≤ p.2 ∧ p.2 ≤ a) := by
  simp only [fourArms,Finset.mem_union,anti_mem,mem_rootArms,anti]
  omega

private theorem four_card (a b : ℕ) : (fourArms a b).card = 2*(a+b)+1 := by
  have inter : rootArms a a ∩ (rootArms b b).image anti = {(0,0)} := by
    ext p
    simp only [Finset.mem_inter,Finset.mem_singleton,anti_mem,mem_rootArms,anti]
    constructor
    · intro h
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · rintro rfl
      dsimp
      omega
  have h := Finset.card_union_add_card_inter (rootArms a a) ((rootArms b b).image anti)
  rw [inter,Finset.card_singleton,Finset.card_image_of_injective _ anti_involutive.injective,
    rootArms_card,rootArms_card] at h
  change (fourArms a b).card + 1 = _ at h
  omega

private theorem four_center (a b : ℕ) : CenteredDiagonal (fourArms a b) := by
  have hroot : (0,0) ∈ fourArms a b := Finset.mem_union_left _ (rootArms_root a a)
  refine ⟨hroot,?_,?_⟩
  · have e : symShape (sr 1) (fourArms a b) = (fourArms a b).image (diag 0) := by
      unfold symShape
      congr 1
      funext p
      change (-(-p.2),p.1) = diag 0 p
      simp [diag]
    rw [e]
    ext p
    simp only [Finset.mem_image,mem_four]
    constructor
    · rintro ⟨q,hq,rfl⟩
      dsimp [diag]
      omega
    · intro h
      refine ⟨diag 0 p,?_,diag_involutive 0 p⟩
      dsimp [diag]
      omega
  · intro p hp eq
    rw [mem_four] at hp
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

private theorem four_tree (a b : ℕ) : tree37 (fourArms a b) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp q hq he hl
    rw [mem_four] at hp hq ⊢
    dsimp
    omega
  · intro p hp q hq he hl
    rw [mem_four] at hp hq ⊢
    dsimp
    omega
  · intro p hp he hn hne
    rw [mem_four] at hp he hn hne
    dsimp at *
    omega

private theorem four_connected (a b : ℕ) : (cellGraph (fourArms a b)).Connected :=
  share_cell_connected (rootArms_connected a a) (anti_connected (rootArms_connected b b))
    (rootArms_root a a) ((anti_mem _ _).mpr (rootArms_root b b))

private noncomputable def fourDiagonal (k : ℕ) (i : Fin k) : DiagFixed (2*(k+1)) := by
  let a := i.val+1
  let b := k-i.val
  refine normalizedDiagonal (2*(k+1)) (fourArms a b) 0 ?_
    (four_connected a b) (four_tree a b) ?_
  · have h := i.isLt
    rw [four_card]
    dsimp [a,b]
    omega
  · intro p hp
    rw [mem_four] at hp ⊢
    dsimp [diag]
    omega

private theorem four_child_membership (k : ℕ) (i : Fin k) :
    (1,0) ∈ fourArms (i.val+1) (k-i.val) ∧
      (0,-1) ∈ fourArms (i.val+1) (k-i.val) := by
  have hi := i.isLt
  refine ⟨(mem_four _ _ _).mpr (Or.inl ⟨rfl,by dsimp; omega,by dsimp; omega⟩),?_⟩
  exact (mem_four _ _ _).mpr (Or.inr ⟨rfl,by dsimp; omega,by dsimp; omega⟩)

private theorem four_injective (k : ℕ) : Function.Injective (fourDiagonal k) := by
  intro i j e
  have hEq : norm37 (fourArms (i.val+1) (k-i.val)) =
      norm37 (fourArms (j.val+1) (k-j.val)) := congrArg (fun a : DiagFixed _ => a.1.1) e
  have sh := norm_inj_on_centered (four_center _ _) (four_center _ _) hEq
  have bound (i j : Fin k) (e : fourArms (i.val+1) (k-i.val) = fourArms (j.val+1) (k-j.val)) :
      i.val ≤ j.val := by
    have hp : (((i.val+1 : ℕ) : ℤ),0) ∈ fourArms (i.val+1) (k-i.val) := by
      rw [mem_four]
      dsimp
      omega
    rw [e,mem_four] at hp
    dsimp at hp
    omega
  exact Fin.ext (le_antisymm (bound i j sh) (bound j i sh.symm))

private theorem four_norm_form {k : ℕ} (s : Shape37) (c : Cell37)
    (card : s.card = 2*(k+1)+1) (hr : c ∈ s) (ht : tree37 s)
    (conn : (cellGraph s).Connected)
    (regions : ∀ p ∈ s, (c.1 ≤ p.1 ∧ p.2 ≤ c.2) ∨ (p.1 ≤ c.1 ∧ c.2 ≤ p.2))
    (stable : ∀ p ∈ s, diag (c.1-c.2) p ∈ s)
    (east : (c.1+1,c.2) ∈ s) (south : (c.1,c.2-1) ∈ s) :
    ∃ i : Fin k, norm37 (fourArms (i.val+1) (k-i.val)) = norm37 s := by
  have hn : s.Nonempty := ⟨c,hr⟩
  let dx := (s.image Prod.fst).max' (hn.image _)
  let ly := (s.image Prod.snd).min' (hn.image _)
  have x_limit (p : Cell37) (hp : p ∈ s) : p.1 ≤ dx :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  have y_limit (p : Cell37) (hp : p ∈ s) : ly ≤ p.2 :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
  have dxpos : c.1+1 ≤ dx := x_limit _ east
  have lyneg : ly ≤ c.2-1 := y_limit _ south
  have xEnd : (dx,c.2) ∈ s := by
    obtain ⟨p,hp,pex⟩ := Finset.mem_image.mp (show dx ∈ s.image Prod.fst from Finset.max'_mem _ _)
    have hreg : c.1 ≤ p.1 ∧ p.2 ≤ c.2 := (regions p hp).resolve_right (by omega)
    have h := (diagonal_when_four_arms hr hp ht conn east south hreg.1 hreg.2).resolve_left (by omega)
    exact (show p = (dx,c.2) from Prod.ext pex h) ▸ hp
  have yEnd : (c.1,ly) ∈ s := by
    obtain ⟨p,hp,pey⟩ := Finset.mem_image.mp (show ly ∈ s.image Prod.snd from Finset.min'_mem _ _)
    have hreg : c.1 ≤ p.1 ∧ p.2 ≤ c.2 := (regions p hp).resolve_right (by omega)
    have h := (diagonal_when_four_arms hr hp ht conn east south hreg.1 hreg.2).resolve_right (by omega)
    exact (show p = (c.1,ly) from Prod.ext h pey) ▸ hp
  have half_mem (p : Cell37) : p ∈ southeastHalf s c ↔
      (p.2 = c.2 ∧ c.1 < p.1 ∧ p.1 ≤ dx) ∨
      (p.1 = c.1 ∧ ly ≤ p.2 ∧ p.2 < c.2) := by
    constructor
    · intro hp
      obtain ⟨hm,hx,hy,hne⟩ := Finset.mem_filter.mp hp
      rcases diagonal_when_four_arms hr hm ht conn east south hx hy with ex | ey
      · have ps := (y_limit p hm)
        exact Or.inr ⟨ex,ps,lt_of_le_of_ne hy (fun e => hne (Prod.ext ex e))⟩
      · exact Or.inl ⟨ey,lt_of_le_of_ne hx (fun e => hne (Prod.ext e.symm ey)),x_limit _ hm⟩
    · rintro (⟨ey,h₁,h₂⟩ | ⟨ex,h₁,h₂⟩)
      · have hm := row_interval ht hr xEnd h₁.le h₂
        refine Finset.mem_filter.mpr ⟨?_,h₁.le,ey.le,?_⟩
        · exact (show (p.1,c.2) = p from Prod.ext rfl ey.symm) ▸ hm
        · intro h
          have e := congrArg Prod.fst h
          omega
      · have hm := col_interval ht yEnd hr h₁ h₂.le
        refine Finset.mem_filter.mpr ⟨?_,ex.ge,h₂.le,?_⟩
        · exact (show (c.1,p.2) = p from Prod.ext ex.symm rfl) ▸ hm
        · intro h
          have e := congrArg Prod.snd h
          omega
  let a := (dx-c.1).toNat
  let b := (c.2-ly).toNat
  have ea : (a : ℤ) = dx-c.1 := by dsimp [a]; omega
  have eb : (b : ℤ) = c.2-ly := by dsimp [b]; omega
  have shape : translate37 c (fourArms a b) = s := by
    ext p
    rw [← diagonal_of_half hr stable regions]
    simp only [mem_translate,mem_four,diagonal_mem,half_mem]
    dsimp [diag]
    have eq : p = c ↔ p.1 = c.1 ∧ p.2 = c.2 := Prod.ext_iff
    rw [eq]
    omega
  have hsize := card
  rw [← shape,translate37,Finset.card_image_of_injective _ (move_injective _),four_card] at hsize
  let i : Fin k := ⟨a-1,by omega⟩
  have e₁ : i.val+1 = a := by dsimp [i]; omega
  have e₂ : k-i.val = b := by dsimp [i]; omega
  refine ⟨i,?_⟩
  have hnon : (fourArms a b).Nonempty := ⟨(0,0),(four_center _ _).1⟩
  rw [e₁,e₂,← shape,norm_translate _ hnon]

private abbrev DiagCode (k : ℕ) := RootedNE k ⊕ (RootedNE k ⊕ Fin k)

private def rawDiagonal (k : ℕ) : DiagCode k → Shape37
  | Sum.inl a => eastShape a.1.1
  | Sum.inr (Sum.inl a) => (eastShape a.1.1).image anti
  | Sum.inr (Sum.inr i) => fourArms (i.val+1) (k-i.val)

private noncomputable def decodeDiagonal (k : ℕ) : DiagCode k → DiagFixed (2*(k+1))
  | Sum.inl a => eastDiagonal a
  | Sum.inr (Sum.inl a) => southDiagonal a
  | Sum.inr (Sum.inr i) => fourDiagonal k i

private theorem decode_normal (k : ℕ) (x : DiagCode k) :
    (decodeDiagonal k x).1.1 = norm37 (rawDiagonal k x) := by
  rcases x with a | a
  · rfl
  · rcases a <;> rfl

private theorem raw_centered (k : ℕ) (x : DiagCode k) :
    CenteredDiagonal (rawDiagonal k x) := by
  rcases x with a | a
  · exact east_centered a
  · rcases a with a | a
    · exact anti_centered (east_centered a)
    · exact four_center _ _

private theorem decode_diagonal_injective (k : ℕ) : Function.Injective (decodeDiagonal k) := by
  intro x y e
  have ef := congrArg (fun a : DiagFixed (2*(k+1)) => a.1.1) e
  rw [decode_normal,decode_normal] at ef
  have hs := norm_inj_on_centered (raw_centered k x) (raw_centered k y) ef
  rcases x with a | a <;> rcases y with b | b
  · exact congrArg Sum.inl (east_diagonal_injective k e)
  · rcases b with b | b
    · change eastShape a.1.1 = (eastShape b.1.1).image anti at hs
      exact ((south_child_membership b).1 (hs ▸ (east_child_membership a).1)).elim
    · change eastShape a.1.1 = fourArms (b.val+1) (k-b.val) at hs
      exact ((east_child_membership a).2 (hs.symm ▸ (four_child_membership k b).2)).elim
  · rcases a with a | a
    · change (eastShape a.1.1).image anti = eastShape b.1.1 at hs
      exact ((south_child_membership a).1 (hs.symm ▸ (east_child_membership b).1)).elim
    · change fourArms (a.val+1) (k-a.val) = eastShape b.1.1 at hs
      exact ((east_child_membership b).2 (hs ▸ (four_child_membership k a).2)).elim
  · rcases a with a | a <;> rcases b with b | b
    · change (eastShape a.1.1).image anti = (eastShape b.1.1).image anti at hs
      have he := congrArg (fun s : Shape37 => s.image anti) hs
      rw [anti_shape_involutive,anti_shape_involutive] at he
      have eq : eastDiagonal a = eastDiagonal b := Subtype.ext (Subtype.ext (congrArg norm37 he))
      exact congrArg Sum.inr (congrArg Sum.inl (east_diagonal_injective k eq))
    · change (eastShape a.1.1).image anti = fourArms (b.val+1) (k-b.val) at hs
      exact ((south_child_membership a).1 (hs.symm ▸ (four_child_membership k b).1)).elim
    · change fourArms (a.val+1) (k-a.val) = (eastShape b.1.1).image anti at hs
      exact ((south_child_membership b).1 (hs ▸ (four_child_membership k a).1)).elim
    · exact congrArg Sum.inr (congrArg Sum.inr (four_injective k e))

private theorem decode_diagonal_surjective (k : ℕ) : Function.Surjective (decodeDiagonal k) := by
  classical
  intro a
  let s : Shape37 := a.1.1
  obtain ⟨c,hc,stable,regions⟩ := diagonal_in_quadrants a
  have ha : s ∈ eligibleShapes (2*(k+1)) := a.1.2
  obtain ⟨hfixed,ht⟩ := Finset.mem_filter.mp ha
  obtain ⟨hcard,conn⟩ := fixed_shape hfixed
  have norm : norm37 s = s := fixed_shape_normalized hfixed
  have half_size : (southeastHalf s c).card = k+1 := by
    have eq := diagonal_of_half hc stable regions
    have size := diagonal_card_from_half c (southeastHalf s c) (fun p hp => (Finset.mem_filter.mp hp).2)
    rw [eq] at size
    change s.card = _ at size
    omega
  by_cases east : (c.1+1,c.2) ∈ s
  · by_cases south : (c.1,c.2-1) ∈ s
    · obtain ⟨i,hi⟩ := four_norm_form s c hcard hc ht conn regions stable east south
      exact ⟨Sum.inr (Sum.inr i), Subtype.ext (Subtype.ext (hi.trans norm))⟩
    · let r := rootedOfEast k s c half_size hc ht conn regions east south
      have hr := east_norm_form s c half_size hc ht conn regions stable east south
      exact ⟨Sum.inl r,Subtype.ext (Subtype.ext (hr.trans norm))⟩
  · have south : (c.1,c.2-1) ∈ s := by
      have hnon : (southeastHalf s c).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p,hp⟩ := hnon
      obtain ⟨hm,hx,hy,hn⟩ := Finset.mem_filter.mp hp
      exact (southeast_neighbor hc hm ht conn hx hy hn).resolve_left east
    obtain ⟨r,hr⟩ := south_norm_form s c half_size hc ht conn regions stable east south
    exact ⟨Sum.inr (Sum.inl r),Subtype.ext (Subtype.ext (hr.trans norm))⟩

private theorem diagonal_odd_size_card (k : ℕ) :
    Nat.card (DiagFixed (2*(k+1))) = 2 * Nat.card (RootedNE k) + k := by
  classical
  have e := Nat.card_congr (Equiv.ofBijective (decodeDiagonal k)
    ⟨decode_diagonal_injective k,decode_diagonal_surjective k⟩)
  rw [← e,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,
    ← Nat.card_eq_fintype_card]
  omega

private theorem diagonal_singleton_card : Nat.card (DiagFixed 0) = 1 := by
  let s := fourArms 0 0
  have hsym (p : Cell37) (hp : p ∈ s) : diag 0 p ∈ s := by
    simp only [s,mem_four,diag] at hp ⊢
    omega
  let a : DiagFixed 0 := normalizedDiagonal 0 s 0 (four_card 0 0) (four_connected 0 0)
    (four_tree 0 0) hsym
  have k (b : DiagFixed 0) : b.1.1 = {(0,0)} := by
    classical
    have h : b.1.1 ∈ eligibleShapes 0 := b.1.2
    exact (by simpa [fixed37] using (Finset.mem_filter.mp h).1)
  exact Nat.card_eq_one_iff_exists.mpr ⟨a,fun b =>
    Subtype.ext (Subtype.ext ((k b).trans (k a).symm))⟩

theorem diagonal_fixed_count (k : ℕ) :
    (fixedCount k (sr 1) : ℤ) = diagonal k := by
  by_cases hk : k % 2 = 0
  · let m := k/2
    have showEven : k = 2*m := by dsimp [m]; omega
    rcases hm : m with _ | n
    · have e : k = 0 := by rw [showEven,hm]
      rw [e]
      change (Nat.card (DiagFixed 0) : ℤ) = 1
      rw [diagonal_singleton_card]
      rfl
    · have e : k = 2*(n+1) := by rw [showEven,hm]
      rw [e]
      change (Nat.card (DiagFixed (2*(n+1))) : ℤ) = diagonal (2*(n+1))
      rw [diagonal_odd_size_card,rooted_ne_count]
      have parity : 2*(n+1) % 2 = 0 := by omega
      have half : 2*(n+1) / 2 = n+1 := by omega
      have sufficient : n+1 ≤ 2^(n+1) := (Nat.lt_pow_self (by decide : 1 < 2) : n+1 < 2^(n+1)).le
      simp only [diagonal,parity,ite_eq_left,half, Nat.cast_add,Nat.cast_ofNat,
        Nat.cast_mul,Nat.cast_sub sufficient,Nat.cast_pow]
      rw [pow_succ (2 : ℤ) (n+1)]
      ring
  · exact diagonal_fixed_count_of_odd_offset k hk

end PolyominoCount
