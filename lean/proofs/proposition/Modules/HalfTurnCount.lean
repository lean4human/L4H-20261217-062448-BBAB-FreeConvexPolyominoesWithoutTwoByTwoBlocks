import HalfTurnGeometry
import DiagonalReflectionCount

namespace PolyominoCount

open SimpleGraph DihedralGroup MulAction

private def rightHalf (s : Shape37) (c : Cell37) : Shape37 :=
  s.filter fun p => c.1 < p.1

private theorem rightHalf_mem (s : Shape37) (c p : Cell37) :
    p ∈ rightHalf s c ↔ p ∈ s ∧ c.1 < p.1 :=
  Finset.mem_filter

private theorem right_half_connected {s : Shape37} {c : Cell37} (ht : tree37 s)
    (conn : (cellGraph s).Connected) (east : (c.1+1,c.2) ∈ s) :
    (cellGraph (rightHalf s c)).Connected ∧ tree37 (rightHalf s c) := by
  have eq : rightHalf s c = s.filter fun p => c.1+1 ≤ p.1 := by
    ext p
    rw [rightHalf_mem, Finset.mem_filter]
    constructor <;> rintro ⟨hm,hx⟩ <;> exact ⟨hm,by omega⟩
  rw [eq]
  have h : (s.filter fun p => c.1+1 ≤ p.1).Nonempty :=
    ⟨(c.1+1,c.2),Finset.mem_filter.mpr ⟨east,le_rfl⟩⟩
  exact ⟨connected_filter_east ht conn _ h,tree_filter_east ht _⟩

private theorem right_half_cover_edge {s : Shape37} (c : Cell37)
    (stable : ∀ p ∈ s, halfAbout (2*c.1+1,2*c.2) p ∈ s) :
    rightHalf s c ∪ (rightHalf s c).image (halfAbout (2*c.1+1,2*c.2)) = s := by
  ext p
  simp only [Finset.mem_union,rightHalf_mem,Finset.mem_image]
  constructor
  · rintro (⟨hp,_⟩ | ⟨q,hq,rfl⟩)
    · exact hp
    · exact stable _ hq.1
  · intro hp
    by_cases hx : c.1 < p.1
    · exact Or.inl ⟨hp,hx⟩
    · let d : Cell37 := (2*c.1+1,2*c.2)
      have ht : halfAbout d p ∈ rightHalf s c :=
        (rightHalf_mem _ _ _).mpr ⟨stable p hp,by dsimp [d,halfAbout]; omega⟩
      exact Or.inr ⟨_,(rightHalf_mem _ _ _).mp ht,half_involutive d p⟩

private theorem right_half_cover_cell {s : Shape37} (c : Cell37) (hc : c ∈ s)
    (line : ∀ p ∈ s, p.1 = c.1 → p = c)
    (stable : ∀ p ∈ s, halfAbout (2*c.1,2*c.2) p ∈ s) :
    insert c (rightHalf s c ∪ (rightHalf s c).image (halfAbout (2*c.1,2*c.2))) = s := by
  ext p
  simp only [Finset.mem_insert,Finset.mem_union,rightHalf_mem,Finset.mem_image]
  constructor
  · rintro (rfl | ⟨hp,_⟩ | ⟨q,hq,rfl⟩)
    · exact hc
    · exact hp
    · exact stable _ hq.1
  · intro hp
    rcases lt_trichotomy c.1 p.1 with hx | hx | hx
    · exact Or.inr (Or.inl ⟨hp,hx⟩)
    · exact Or.inl (line p hp hx.symm)
    · let d : Cell37 := (2*c.1,2*c.2)
      have ht : halfAbout d p ∈ rightHalf s c :=
        (rightHalf_mem _ _ _).mpr ⟨stable p hp,by dsimp [d,halfAbout]; omega⟩
      exact Or.inr (Or.inr ⟨_,(rightHalf_mem _ _ _).mp ht,half_involutive d p⟩)

theorem half_right_size_edge {s : Shape37} (c : Cell37)
    (stable : ∀ p ∈ s, halfAbout (2*c.1+1,2*c.2) p ∈ s) :
    s.card = 2*(rightHalf s c).card := by
  have he := half_card_of_odd_coordinate (2*c.1+1,2*c.2) Prod.fst (2*c.1+1)
    (by omega) (fun _ => rfl) stable
  have filter : s.filter (fun p : Cell37 => 2*c.1+1 < 2*p.1) = rightHalf s c := by
    ext p
    rw [rightHalf_mem,Finset.mem_filter]
    constructor <;> rintro ⟨hm,hx⟩ <;> exact ⟨hm,by omega⟩
  rw [filter] at he
  exact he

theorem half_right_size_cell {s : Shape37} (c : Cell37) (hc : c ∈ s)
    (line : ∀ p ∈ s, p.1 = c.1 → p = c)
    (stable : ∀ p ∈ s, halfAbout (2*c.1,2*c.2) p ∈ s) :
    s.card = 2*(rightHalf s c).card+1 := by
  let t := rightHalf s c
  let reflect := halfAbout (2*c.1,2*c.2)
  have mirror (p : Cell37) (hp : p ∈ t.image reflect) : p.1 < c.1 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have hx := ((rightHalf_mem _ _ _).mp hq).2
    dsimp [reflect,halfAbout]
    omega
  have disj : Disjoint t (t.image reflect) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_gt ((rightHalf_mem _ _ _).mp hp).2) (mirror p hq)
  have fresh : c ∉ t ∪ t.image reflect := by
    intro hp
    rcases Finset.mem_union.mp hp with h | h
    · exact lt_irrefl _ ((rightHalf_mem _ _ _).mp h).2
    · exact lt_irrefl _ (mirror c h)
  have eq := right_half_cover_cell c hc line stable
  change s.card = 2*t.card+1
  rw [← eq,Finset.card_insert_of_notMem fresh,Finset.card_union_of_disjoint disj,
    Finset.card_image_of_injective _ (half_involutive (2*c.1,2*c.2)).injective]
  omega

theorem vertical_line_singleton {s : Shape37} (c : Cell37) (hc : c ∈ s) (ht : tree37 s)
    (north : (c.1,c.2+1) ∉ s) (south : (c.1,c.2-1) ∉ s) :
    ∀ p ∈ s, p.1 = c.1 → p = c := by
  intro p hp hx
  have hp' : (c.1,p.2) ∈ s := by simpa only [← hx,Prod.eta] using hp
  rcases lt_trichotomy p.2 c.2 with hy | hy | hy
  · exact (south (col_interval ht hp' hc (by omega) (by omega))).elim
  · exact Prod.ext hx hy
  · exact (north (col_interval ht hc hp' (by omega) (by omega))).elim

private def canonicalRight (below : Bool) (s : Shape37) : Shape37 :=
  if below then atEastHalf (0,0) s else translate37 (1,0) s

private theorem canonical_right_card (below : Bool) (s : Shape37) :
    (canonicalRight below s).card = s.card := by
  cases below
  · change (s.image (move37 (1,0))).card = _
    exact Finset.card_image_of_injective _ (move_injective _)
  · change ((s.image flipY).image (move37 (1,0))).card = _
    rw [Finset.card_image_of_injective _ (move_injective _),
      Finset.card_image_of_injective _ flipY_inverse.injective]

private theorem canonical_right_facts {k : ℕ} (below : Bool) (a : RootedNE k) :
    (1,0) ∈ canonicalRight below a.1.1 ∧
    (cellGraph (canonicalRight below a.1.1)).Connected ∧ tree37 (canonicalRight below a.1.1) ∧
    ∀ p ∈ canonicalRight below a.1.1, 1 ≤ p.1 ∧
      if below then p.2 ≤ 0 else 0 ≤ p.2 := by
  obtain ⟨_,conn,ht,region⟩ := rooted_shape_facts a
  cases below
  · change (1,0) ∈ translate37 (1,0) a.1.1 ∧ _ ∧ _ ∧ _
    refine ⟨Finset.mem_image.mpr ⟨(0,0),a.2,rfl⟩,translate_connected conn _,
      tree_translate ht _,fun p hp => ?_⟩
    have h := region _ ((mem_translate _ _ _).mp hp)
    dsimp at h
    change 1 ≤ p.1 ∧ 0 ≤ p.2
    omega
  · change (1,0) ∈ atEastHalf (0,0) a.1.1 ∧ _ ∧ _ ∧ _
    have hIso := (flipY_iso a.1.1).isTree_iff.mp ⟨conn,cellGraph_acyclic ht⟩
    refine ⟨(atEastHalf_mem _ _ _).mpr (by simpa using a.2),
      translate_connected hIso.connected _,tree_translate (flipY_tree ht) _,fun p hp => ?_⟩
    have h := region _ ((atEastHalf_mem _ _ _).mp hp)
    dsimp at h
    simp only [ite_true]
    omega

private theorem canonical_right_injective (below : Bool) : Function.Injective (canonicalRight below) := by
  intro s t e
  cases below
  · apply Finset.ext
    intro p
    change translate37 (1,0) s = translate37 (1,0) t at e
    have h := Finset.ext_iff.mp e (p.1+1,p.2)
    rw [mem_translate,mem_translate] at h
    have he : ((p.1+1,p.2).1-(1,0).1,(p.1+1,p.2).2-(1,0).2) = p :=
      Prod.ext (by dsimp; omega) (by dsimp; omega)
    rwa [he] at h
  · change atEastHalf (0,0) s = atEastHalf (0,0) t at e
    have h := congrArg (rootEastHalf (0,0)) e
    rwa [root_east,root_east] at h

private def Straight (s : Shape37) : Prop := ∀ p ∈ s, p.2 = 0

private theorem canonical_right_straight {k : ℕ} (below : Bool) (a : RootedNE k) :
    Straight (canonicalRight below a.1.1) ↔ Straight a.1.1 := by
  cases below
  · constructor
    · intro h p hp
      have hq : move37 (1,0) p ∈ canonicalRight false a.1.1 := Finset.mem_image_of_mem _ hp
      simpa [move37] using h (move37 (1,0) p) hq
    · intro h p hp
      have hq := h _ ((mem_translate _ _ _).mp hp)
      dsimp at hq
      omega
  · constructor
    · intro h p hp
      have hq : (p.1+1,-p.2) ∈ canonicalRight true a.1.1 := by
        change (p.1+1,-p.2) ∈ atEastHalf (0,0) a.1.1
        rw [atEastHalf_mem]
        have eq : ((p.1+1,-p.2).1-(0,0).1-1,(0,0).2-(p.1+1,-p.2).2) = p :=
          Prod.ext (by dsimp; omega) (by dsimp; omega)
        rwa [eq]
      have he := h _ hq
      dsimp at he
      omega
    · intro h p hp
      change p ∈ atEastHalf (0,0) a.1.1 at hp
      have hq := h _ ((atEastHalf_mem _ _ _).mp hp)
      dsimp at hq
      omega

private theorem right_with_root_code {s : Shape37} {c : Cell37} {k : ℕ}
    (ht : tree37 s) (conn : (cellGraph s).Connected) (east : (c.1+1,c.2) ∈ s)
    (card : (rightHalf s c).card = k+1)
    (signs : (∀ p ∈ rightHalf s c, c.2 ≤ p.2) ∨ (∀ p ∈ rightHalf s c, p.2 ≤ c.2)) :
    ∃ (below : Bool) (a : RootedNE k), (below = true → ¬ Straight a.1.1) ∧
      translate37 c (canonicalRight below a.1.1) = rightHalf s c := by
  classical
  let t := rightHalf s c
  obtain ⟨hc,htree⟩ := right_half_connected ht conn east
  have root : (c.1+1,c.2) ∈ t := (rightHalf_mem _ _ _).mpr ⟨east,by dsimp; omega⟩
  by_cases up : ∀ p ∈ t, c.2 ≤ p.2
  · let d : Cell37 := (-c.1-1,-c.2)
    let r := translate37 d t
    have hcard : r.card = k+1 := (Finset.card_image_of_injective _ (move_injective _)).trans card
    have hroot : (0,0) ∈ r := by
      rw [mem_translate]
      have eq : (((0 : ℤ),0).1-d.1,((0 : ℤ),0).2-d.2) = (c.1+1,c.2) :=
        Prod.ext (by dsimp [d]; omega) (by dsimp [d]; omega)
      rwa [eq]
    have reg (p : Cell37) (hp : p ∈ r) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
      have hm := (mem_translate d p t).mp hp
      have hx := ((rightHalf_mem _ _ _).mp hm).2
      have hy := up _ hm
      dsimp [d] at hx hy
      omega
    let a := rootedFromShape k r hcard (tree_translate htree d) (translate_connected hc d) hroot reg
    refine ⟨false,a,by simp,?_⟩
    change translate37 c (translate37 (1,0) (translate37 d t)) = t
    rw [translate_translate,translate_translate]
    have eq : move37 (move37 c (1,0)) d = (0,0) := by
      ext <;> dsimp [move37,d] <;> omega
    rw [eq]
    have hzero : move37 (0,0) = id := by funext p; simp [move37]
    simp [translate37,hzero]
  · have down := signs.resolve_left up
    let r := rootEastHalf c t
    have hcard : r.card = k+1 := by
      change ((t.image flipY).image (move37 (-c.1-1,c.2))).card = _
      rw [Finset.card_image_of_injective _ (move_injective _),
        Finset.card_image_of_injective _ flipY_inverse.injective, card]
    have hroot : (0,0) ∈ r := by
      rw [rootEastHalf_mem]
      simpa using root
    have reg (p : Cell37) (hp : p ∈ r) : 0 ≤ p.1 ∧ 0 ≤ p.2 := by
      have hm := (rootEastHalf_mem c p t).mp hp
      have hx := ((rightHalf_mem _ _ _).mp hm).2
      have hy := down _ hm
      dsimp at hx hy
      omega
    have conn' := (flipY_iso t).isTree_iff.mp ⟨hc,cellGraph_acyclic htree⟩
    let a := rootedFromShape k r hcard (tree_translate (flipY_tree htree) _)
      (translate_connected conn'.connected _) hroot reg
    refine ⟨true,a,fun _ straight => up (fun p hp => ?_),?_⟩
    · let q : Cell37 := (p.1-c.1-1,c.2-p.2)
      have hq : q ∈ r := by
        rw [rootEastHalf_mem]
        have e : (q.1+c.1+1,c.2-q.2) = p :=
          Prod.ext (by dsimp [q]; omega) (by dsimp [q]; omega)
        rwa [e]
      have hy := straight q hq
      dsimp [q] at hy
      omega
    · change translate37 c (atEastHalf (0,0) r) = t
      change translate37 c (translate37 (1,0) (r.image flipY)) = t
      rw [translate_translate]
      have shift : move37 c (1,0) = (c.1+1,c.2) := by
        ext <;> simp [move37,add_comm]
      rw [shift]
      exact unroot_east c t

private theorem half_image_mem (d : Cell37) (s : Shape37) (p : Cell37) :
    p ∈ s.image (halfAbout d) ↔ halfAbout d p ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    rwa [half_involutive d q]
  · exact fun h => ⟨_,h,half_involutive d p⟩

private theorem halfImage_tree (d : Cell37) {s : Shape37} (ht : tree37 s) :
    tree37 (s.image (halfAbout d)) := by
  have eq : s.image (halfAbout d) = translate37 d (R37 (R37 s)) := by
    unfold translate37 R37
    rw [Finset.image_image,Finset.image_image]
    congr 1
    funext p
    ext <;> simp [halfAbout,move37,turn37,sub_eq_add_neg,add_comm]
  rw [eq]
  exact tree_translate (tree_turn (tree_turn ht)) d

private theorem halfImage_conn (d : Cell37) {s : Shape37} (conn : (cellGraph s).Connected) :
    (cellGraph (s.image (halfAbout d))).Connected := by
  let f : cellGraph s →g cellGraph (s.image (halfAbout d)) := {
    toFun := fun p => ⟨halfAbout d p.1,Finset.mem_image_of_mem _ p.2⟩
    map_rel' := by
      intro p q h
      change latticeAdj (halfAbout d p.1) (halfAbout d q.1)
      change latticeAdj p.1 q.1 at h
      simp only [halfAbout,latticeAdj] at *
      rcases h with h | h | h | h <;> omega }
  apply conn.map f
  intro p
  obtain ⟨q,h,hq⟩ := Finset.mem_image.mp p.2
  exact ⟨⟨q,h⟩,Subtype.ext hq⟩

private theorem glue_horizontal {l r : Shape37} (treeL : tree37 l) (treeR : tree37 r)
    (connL : (cellGraph l).Connected) (connR : (cellGraph r).Connected)
    (lc : (0,0) ∈ l) (rc : (1,0) ∈ r)
    (boundL : ∀ p ∈ l, p.1 ≤ 0) (boundR : ∀ p ∈ r, 1 ≤ p.1)
    (sameHeight : ∀ p ∈ l, ∀ q ∈ r, p.2 = q.2 → p.2 = 0) :
    tree37 (l ∪ r) ∧ (cellGraph (l ∪ r)).Connected := by
  have toLeft (p : Cell37) (hp : p ∈ l ∪ r) (hx : p.1 ≤ 0) : p ∈ l :=
    (Finset.mem_union.mp hp).resolve_right (fun h => by have h := boundR _ h; omega)
  have toRight (p : Cell37) (hp : p ∈ l ∪ r) (hx : 1 ≤ p.1) : p ∈ r :=
    (Finset.mem_union.mp hp).resolve_left (fun h => by have h := boundL _ h; omega)
  constructor
  · refine ⟨?_,?_,?_⟩
    · intro p hp q hq eq ord
      by_cases hx : p.1 ≤ 0
      · exact Finset.mem_union_left _ (treeL.1 p (toLeft p hp hx) q (toLeft q hq (by omega)) eq ord)
      · exact Finset.mem_union_right _ (treeR.1 p (toRight p hp (by omega)) q (toRight q hq (by omega)) eq ord)
    · intro p hp q hq eq ord
      by_cases hl : q.1 ≤ 0
      · exact Finset.mem_union_left _ (treeL.2.1 p (toLeft p hp (by omega)) q (toLeft q hq hl) eq ord)
      · by_cases hr : 1 ≤ p.1
        · exact Finset.mem_union_right _ (treeR.2.1 p (toRight p hp hr) q (toRight q hq (by omega)) eq ord)
        · have h := toLeft p hp (by omega)
          have hy := sameHeight p h q (toRight q hq (by omega)) eq
          by_cases hp0 : p.1 = 0
          · have e : (p.1+1,p.2) = (1,0) := Prod.ext (by dsimp; omega) hy
            exact Finset.mem_union_right _ (e ▸ rc)
          · exact Finset.mem_union_left _ (treeL.2.1 p h (0,0) lc hy (by dsimp; omega))
    · intro p hp he hn hd
      by_cases h : p.1 < 0
      · exact treeL.2.2 p (toLeft p hp h.le) (toLeft _ he (by dsimp; omega))
          (toLeft _ hn (by dsimp; omega)) (toLeft _ hd (by dsimp; omega))
      · by_cases hh : 0 < p.1
        · exact treeR.2.2 p (toRight p hp (by omega)) (toRight _ he (by dsimp; omega))
            (toRight _ hn (by dsimp; omega)) (toRight _ hd (by dsimp; omega))
        · have y := sameHeight p (toLeft p hp (by omega))
            (p.1+1,p.2) (toRight _ he (by dsimp; omega)) rfl
          have yy := sameHeight (p.1,p.2+1) (toLeft _ hn (by dsimp; omega))
            (p.1+1,p.2+1) (toRight _ hd (by dsimp; omega)) rfl
          dsimp at yy
          omega
  · let fl : cellGraph l →g cellGraph (l ∪ r) := {
      toFun := fun p => ⟨p.1,Finset.mem_union_left _ p.2⟩
      map_rel' := fun h => h }
    let fr : cellGraph r →g cellGraph (l ∪ r) := {
      toFun := fun p => ⟨p.1,Finset.mem_union_right _ p.2⟩
      map_rel' := fun h => h }
    have bridge : (cellGraph (l ∪ r)).Adj (fl ⟨(0,0),lc⟩) (fr ⟨(1,0),rc⟩) := Or.inl ⟨rfl,rfl⟩
    refine (connected_iff_exists_forall_reachable _).mpr ⟨fl ⟨(0,0),lc⟩,fun p => ?_⟩
    rcases Finset.mem_union.mp p.2 with hp | hp
    · exact (connL.preconnected ⟨(0,0),lc⟩ ⟨p.1,hp⟩).map fl
    · exact bridge.reachable.trans ((connR.preconnected ⟨(1,0),rc⟩ ⟨p.1,hp⟩).map fr)

private def horizontalRaw (edge : Bool) (t : Shape37) : Shape37 :=
  if edge then t.image (halfAbout (1,0)) ∪ t
  else insert (0,0) (t.image (halfAbout (0,0)) ∪ t)

private def horizontalParameter (edge : Bool) : Cell37 := (if edge then 1 else 0,0)

private theorem horizontal_mem (edge : Bool) (t : Shape37) (p : Cell37) :
    p ∈ horizontalRaw edge t ↔
      (edge = false ∧ p = (0,0)) ∨ p ∈ t ∨ halfAbout (horizontalParameter edge) p ∈ t := by
  cases edge
  · change p ∈ insert (0,0) (t.image (halfAbout (0,0)) ∪ t) ↔ _
    rw [Finset.mem_insert,Finset.mem_union,half_image_mem]
    simp only [true_and, horizontalParameter, Bool.false_eq_true]
    tauto
  · change p ∈ t.image (halfAbout (1,0)) ∪ t ↔ _
    rw [Finset.mem_union,half_image_mem]
    simp only [Bool.true_eq_false,false_and,false_or,horizontalParameter,ite_true]
    tauto

private theorem horizontal_stable (edge : Bool) (t : Shape37) :
    ∀ p ∈ horizontalRaw edge t, halfAbout (horizontalParameter edge) p ∈ horizontalRaw edge t := by
  intro p hp
  rw [horizontal_mem] at hp ⊢
  rcases hp with ⟨rfl,rfl⟩ | hp | hp
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr (Or.inr ((half_involutive (horizontalParameter edge) p).symm ▸ hp))
  · exact Or.inr (Or.inl hp)

private theorem horizontal_raw_card (edge : Bool) (t : Shape37)
    (reg : ∀ p ∈ t, 1 ≤ p.1) :
    (horizontalRaw edge t).card = 2*t.card + if edge then 0 else 1 := by
  let d := horizontalParameter edge
  have regL (p : Cell37) (hp : p ∈ t.image (halfAbout d)) : p.1 ≤ 0 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have hr := reg q hq
    cases edge <;> dsimp [d,horizontalParameter,halfAbout] <;> omega
  have disj : Disjoint (t.image (halfAbout d)) t := by
    apply Finset.disjoint_left.mpr
    intro p h g
    have h₁ := regL p h
    have h₂ := reg p g
    omega
  have he : (t.image (halfAbout d)).card = t.card :=
    Finset.card_image_of_injective _ (half_involutive d).injective
  cases edge
  · have fresh : (0,0) ∉ t.image (halfAbout (0,0)) ∪ t := by
      intro hp
      rcases Finset.mem_union.mp hp with h | h
      · have h := reg _ ((half_image_mem _ _ _).mp h)
        dsimp [d,horizontalParameter,halfAbout] at h
        omega
      · have h := reg _ h
        omega
    change (insert (0,0) (t.image (halfAbout d) ∪ t)).card = _
    calc
      _ = (t.image (halfAbout d) ∪ t).card + 1 := Finset.card_insert_of_notMem fresh
      _ = _ := by
        rw [Finset.card_union_of_disjoint disj,he]
        simp
        omega
  · change (t.image (halfAbout d) ∪ t).card = _
    rw [Finset.card_union_of_disjoint disj,he]
    simp
    omega

private theorem horizontal_raw_facts {t : Shape37} (edge below : Bool)
    (conn : (cellGraph t).Connected) (tree : tree37 t) (anchor : (1,0) ∈ t)
    (reg : ∀ p ∈ t, 1 ≤ p.1 ∧ if below then p.2 ≤ 0 else 0 ≤ p.2) :
    tree37 (horizontalRaw edge t) ∧ (cellGraph (horizontalRaw edge t)).Connected := by
  let d := horizontalParameter edge
  let left : Shape37 := if edge then t.image (halfAbout d) else (insert (0,0) t).image (halfAbout d)
  have ltree : tree37 left := by
    cases edge
    · exact halfImage_tree _ (insert_root_east_tree anchor tree (fun p hp => (reg p hp).1))
    · exact halfImage_tree _ tree
  have lconn : (cellGraph left).Connected := by
    cases edge
    · exact halfImage_conn _ (insert_connected conn anchor (Or.inl ⟨rfl,rfl⟩))
    · exact halfImage_conn _ conn
  have lroot : (0,0) ∈ left := by
    cases edge
    · exact Finset.mem_image.mpr ⟨(0,0),Finset.mem_insert_self _ _,rfl⟩
    · exact Finset.mem_image.mpr ⟨(1,0),anchor,rfl⟩
  have lmem (p : Cell37) (hp : p ∈ left) :
      p.1 ≤ 0 ∧ if below then 0 ≤ p.2 else p.2 ≤ 0 := by
    have inner : (edge = false ∧ halfAbout d p = (0,0)) ∨ halfAbout d p ∈ t := by
      cases edge
      · change p ∈ (insert (0,0) t).image (halfAbout d) at hp
        rw [half_image_mem,Finset.mem_insert] at hp
        exact hp.imp_left (fun h => ⟨rfl,h⟩)
      · change p ∈ t.image (halfAbout d) at hp
        exact Or.inr ((half_image_mem d t p).mp hp)
    rcases inner with ⟨rfl,e⟩ | hp
    · have ex := congrArg Prod.fst e
      have ey := congrArg Prod.snd e
      cases below <;> dsimp [d,horizontalParameter,halfAbout] at ex ey ⊢ <;> omega
    · have hh := reg _ hp
      cases edge <;> cases below <;>
        dsimp [d,horizontalParameter,halfAbout] at hh ⊢ <;> omega
  have hs : ∀ p ∈ left, ∀ q ∈ t, p.2 = q.2 → p.2 = 0 := by
    intro p hp q hq eq
    have hl := (lmem p hp).2
    have hr := (reg q hq).2
    cases below <;> dsimp at hl hr <;> omega
  have h := glue_horizontal ltree tree lconn conn lroot anchor
    (fun p hp => (lmem p hp).1) (fun p hp => (reg p hp).1) hs
  have hf : left ∪ t = horizontalRaw edge t := by
    cases edge
    · change (insert (0,0) t).image (halfAbout d) ∪ t = _
      rw [Finset.image_insert,Finset.insert_union]
      rfl
    · rfl
  rwa [hf] at h

private abbrev HalfFixed (k : ℕ) := ↥(fixedBy (Eligible k) (r 2 : DihedralGroup 4))

private theorem neg_translate (d : Cell37) (s : Shape37) :
    symShape (r 2) (translate37 d s) = translate37 (-d.1,-d.2) (symShape (r 2) s) := by
  unfold symShape translate37
  rw [Finset.image_image,Finset.image_image]
  congr 1
  funext p
  change (-(move37 d p).1,-(move37 d p).2) = move37 (-d.1,-d.2) (-p.1,-p.2)
  ext <;> simp [move37,add_comm]

private noncomputable def normalizedHalf (k : ℕ) (s : Shape37) (d : Cell37)
    (hcard : s.card = k+1) (conn : (cellGraph s).Connected) (ht : tree37 s)
    (hsym : ∀ p ∈ s, halfAbout d p ∈ s) : HalfFixed k := by
  classical
  let shape : Eligible k := ⟨norm37 s,Finset.mem_filter.mpr
    ⟨norm_mem_fixed_of_tree k hcard ⟨conn,cellGraph_acyclic ht⟩,tree_translate ht _⟩⟩
  refine ⟨shape,show (r 2 : DihedralGroup 4) • shape = shape from Subtype.ext ?_⟩
  change norm37 (symShape (r 2) (translate37 (offset37 s) s)) = norm37 s
  have hn : s.Nonempty := Finset.card_pos.mp (by omega)
  have hsymShape : (symShape (r 2) s).Nonempty := hn.image _
  rw [neg_translate,norm_translate _ hsymShape]
  have he : translate37 d (symShape (r 2) s) = s := by
    have hm : translate37 d (symShape (r 2) s) = s.image (halfAbout d) := by
      unfold translate37 symShape
      rw [Finset.image_image]
      congr 1
      funext p
      change move37 d (-p.1,-p.2) = halfAbout d p
      ext <;> simp [halfAbout,move37,sub_eq_add_neg,add_comm]
    rw [hm]
    ext p
    rw [half_image_mem]
    exact ⟨fun hp => (half_involutive d p) ▸ hsym _ hp,hsym _⟩
  exact (norm_translate d hsymShape).symm.trans (congrArg norm37 he)

private noncomputable def horizontalFixed {k : ℕ} (edge below : Bool) (a : RootedNE k) :
    HalfFixed (2*k + if edge then 1 else 2) := by
  let t := canonicalRight below a.1.1
  obtain ⟨anchor,conn,tree,reg⟩ := canonical_right_facts below a
  obtain ⟨ht,hc⟩ := horizontal_raw_facts edge below conn tree anchor reg
  have size := horizontal_raw_card edge t (fun p hp => (reg p hp).1)
  rw [canonical_right_card, (rooted_shape_facts a).1] at size
  apply normalizedHalf _ _ (horizontalParameter edge) _ hc ht (horizontal_stable edge t)
  cases edge <;> dsimp at size ⊢ <;> omega

private def movedParameter (c d : Cell37) : Cell37 := (d.1+2*c.1,d.2+2*c.2)

private theorem move_half_commute (c d p : Cell37) :
    move37 c (halfAbout d p) = halfAbout (movedParameter c d) (move37 c p) := by
  ext <;> dsimp [movedParameter,move37,halfAbout] <;> omega

private theorem half_param_unique {s : Shape37} (hn : s.Nonempty) {a b : Cell37}
    (ha : ∀ p ∈ s, halfAbout a p ∈ s) (hb : ∀ p ∈ s, halfAbout b p ∈ s) : a = b := by
  let mx := (s.image Prod.fst).max' (hn.image _)
  let my := (s.image Prod.snd).max' (hn.image _)
  have bx (p : Cell37) (hp : p ∈ s) : p.1 ≤ mx :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  have byp (p : Cell37) (hp : p ∈ s) : p.2 ≤ my :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  obtain ⟨p,hp,hx⟩ := Finset.mem_image.mp (show mx ∈ s.image Prod.fst from Finset.max'_mem _ _)
  obtain ⟨q,hq,hy⟩ := Finset.mem_image.mp (show my ∈ s.image Prod.snd from Finset.max'_mem _ _)
  have hx₁ := bx _ (ha _ (hb p hp))
  have hx₂ := bx _ (hb _ (ha p hp))
  have hy₁ := byp _ (ha _ (hb q hq))
  have hy₂ := byp _ (hb _ (ha q hq))
  dsimp [halfAbout] at hx₁ hx₂ hy₁ hy₂
  exact Prod.ext (by omega) (by omega)

private theorem half_params_of_norm_eq {s t : Shape37} {d e : Cell37} (hn : s.Nonempty)
    (hs : ∀ p ∈ s, halfAbout d p ∈ s) (ht : ∀ p ∈ t, halfAbout e p ∈ t)
    (h : norm37 s = norm37 t) :
    ∃ c, translate37 c s = t ∧ movedParameter c d = e := by
  obtain ⟨c,hc⟩ := (norm_equal_iff_translation hn).mp h
  have hh : t.Nonempty := hc ▸ (hn.image (move37 c))
  refine ⟨c,hc,half_param_unique hh ?_ ht⟩
  intro p hp
  rw [← hc] at hp ⊢
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
  rw [← move_half_commute]
  exact Finset.mem_image_of_mem _ (hs _ hq)

private theorem norm_inj_at_half_param {s t : Shape37} {d : Cell37}
    (hn : s.Nonempty) (hs : ∀ p ∈ s, halfAbout d p ∈ s)
    (ht : ∀ p ∈ t, halfAbout d p ∈ t) (h : norm37 s = norm37 t) : s = t := by
  obtain ⟨c,hc,hparam⟩ := half_params_of_norm_eq hn hs ht h
  have hx := congrArg Prod.fst hparam
  have hy := congrArg Prod.snd hparam
  dsimp [movedParameter] at hx hy
  have c0 : c = (0,0) := Prod.ext (by dsimp; omega) (by dsimp; omega)
  rw [c0] at hc
  have he : move37 (0,0) = id := by funext p; simp [move37]
  simpa [translate37,he] using hc

private theorem extract_horizontal_raw (edge : Bool) (t : Shape37)
    (bounds : ∀ p ∈ t, 1 ≤ p.1) :
    rightHalf (horizontalRaw edge t) (0,0) = t := by
  ext p
  rw [rightHalf_mem,horizontal_mem]
  constructor
  · rintro ⟨(⟨_,rfl⟩ | hp | hp),hr⟩
    · omega
    · exact hp
    · have hx := bounds _ hp
      cases edge <;> dsimp [horizontalParameter,halfAbout] at hx <;> omega
  · intro hp
    exact ⟨Or.inr (Or.inl hp),by have h := bounds p hp; dsimp; omega⟩

private theorem horizontal_norm_form (edge : Bool) {k : ℕ} {s : Shape37} {c : Cell37}
    (hc : c ∈ s) (east : (c.1+1,c.2) ∈ s) (ht : tree37 s) (conn : (cellGraph s).Connected)
    (stable : ∀ p ∈ s, halfAbout (movedParameter c (horizontalParameter edge)) p ∈ s)
    (axis : edge = false → ∀ p ∈ s, p.1 = c.1 → p = c)
    (card : (rightHalf s c).card = k+1) :
    ∃ (below : Bool) (a : RootedNE k), (below = true → ¬ Straight a.1.1) ∧
      norm37 (horizontalRaw edge (canonicalRight below a.1.1)) = norm37 s := by
  let d := movedParameter c (horizontalParameter edge)
  have signs := half_right_on_one_side ht conn c d hc east
    (by cases edge <;> dsimp [d,movedParameter,horizontalParameter] <;> omega)
    (by dsimp [d,movedParameter,horizontalParameter]; omega) stable
  have hsign :
      (∀ p ∈ rightHalf s c, c.2 ≤ p.2) ∨ (∀ p ∈ rightHalf s c, p.2 ≤ c.2) := by
    rcases signs with h | h
    · exact Or.inl (fun p hp => h p ((rightHalf_mem _ _ _).mp hp).1 ((rightHalf_mem _ _ _).mp hp).2)
    · exact Or.inr (fun p hp => h p ((rightHalf_mem _ _ _).mp hp).1 ((rightHalf_mem _ _ _).mp hp).2)
  obtain ⟨below,a,hstraight,he⟩ := right_with_root_code ht conn east card hsign
  refine ⟨below,a,hstraight,?_⟩
  let t := canonicalRight below a.1.1
  have ht : translate37 c t = rightHalf s c := he
  have raw : translate37 c (horizontalRaw edge t) = s := by
    have mirror : translate37 c (t.image (halfAbout (horizontalParameter edge))) =
        (translate37 c t).image (halfAbout d) := by
      unfold translate37
      rw [Finset.image_image,Finset.image_image]
      congr 1
      funext p
      exact move_half_commute _ _ _
    cases edge
    · have cover := right_half_cover_cell c hc (axis rfl)
        (show ∀ p ∈ s, halfAbout (2*c.1,2*c.2) p ∈ s from by simpa [d,movedParameter,horizontalParameter] using stable)
      unfold horizontalRaw
      rw [ite_eq_right (by decide : false ≠ true)]
      unfold translate37
      rw [Finset.image_insert,Finset.image_union]
      change insert (move37 c (0,0))
        (translate37 c (t.image (halfAbout (0,0))) ∪ translate37 c t) = s
      have hm : move37 c (0,0) = c := by ext <;> simp [move37]
      rw [hm]
      change insert c (translate37 c (t.image (halfAbout (horizontalParameter false))) ∪ translate37 c t) = s
      rw [mirror,ht,Finset.union_comm]
      simpa [d,movedParameter,horizontalParameter] using cover
    · have cover := right_half_cover_edge c
        (show ∀ p ∈ s, halfAbout (2*c.1+1,2*c.2) p ∈ s from by
          simpa [d,movedParameter,horizontalParameter,add_comm] using stable)
      unfold horizontalRaw
      rw [ite_eq_left rfl]
      unfold translate37
      rw [Finset.image_union]
      change translate37 c (t.image (halfAbout (horizontalParameter true))) ∪ translate37 c t = s
      rw [mirror,ht,Finset.union_comm]
      simpa [d,movedParameter,horizontalParameter,add_comm] using cover
  have root := (canonical_right_facts below a).1
  have non : (horizontalRaw edge t).Nonempty := ⟨(1,0),(horizontal_mem _ _ _).mpr (Or.inr (Or.inl root))⟩
  exact (norm_translate c non).symm.trans (congrArg norm37 raw)

private def swapRaw (s : Shape37) : Shape37 := s.image (diag 0)

private theorem swap_mem (s : Shape37) (p : Cell37) :
    p ∈ swapRaw s ↔ (p.2,p.1) ∈ s := by
  unfold swapRaw
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    simpa [diag] using hq
  · exact fun h => ⟨_,h,by ext <;> simp [diag]⟩

private theorem swap_involution : Function.Involutive swapRaw := by
  intro s
  ext p
  simp [swap_mem]

private theorem swapShape_eq (s : Shape37) :
    symShape (sr 1) s = swapRaw s := by
  unfold symShape swapRaw
  congr 1
  funext p
  change (-(-p.2),p.1) = diag 0 p
  simp [diag]

private theorem swap_norm_eq {s t : Shape37} (hn : s.Nonempty) (h : norm37 s = norm37 t) :
    norm37 (swapRaw s) = norm37 (swapRaw t) := by
  obtain ⟨d,hd⟩ := (norm_equal_iff_translation hn).mp h
  have eq : swapRaw (translate37 d s) = translate37 (d.2,d.1) (swapRaw s) := by
    rw [← swapShape_eq, ← swapShape_eq, swap_translate]
  exact (norm_equal_iff_translation (show (swapRaw s).Nonempty from hn.image _)).mpr
    ⟨(d.2,d.1),eq.symm.trans (congrArg swapRaw hd)⟩

private theorem swap_stable {s : Shape37} {d : Cell37} (h : ∀ p ∈ s, halfAbout d p ∈ s) :
    ∀ p ∈ swapRaw s, halfAbout (d.2,d.1) p ∈ swapRaw s := by
  intro p hp
  rw [swap_mem] at hp ⊢
  exact h _ hp

private def orientedRaw (vertical edge : Bool) (t : Shape37) : Shape37 :=
  if vertical then swapRaw (horizontalRaw edge t) else horizontalRaw edge t

private def orientedParameter (vertical edge : Bool) : Cell37 :=
  if vertical then ((horizontalParameter edge).2,(horizontalParameter edge).1)
  else horizontalParameter edge

private theorem oriented_stable (vertical edge : Bool) (t : Shape37) :
    ∀ p ∈ orientedRaw vertical edge t, halfAbout (orientedParameter vertical edge) p ∈
      orientedRaw vertical edge t := by
  cases vertical
  · exact horizontal_stable edge t
  · exact swap_stable (horizontal_stable edge t)

private noncomputable def orientedFixed {k : ℕ} (vertical edge below : Bool) (a : RootedNE k) :
    HalfFixed (2*k + if edge then 1 else 2) := by
  cases vertical
  · exact horizontalFixed edge below a
  · let t := canonicalRight below a.1.1
    let s := horizontalRaw edge t
    obtain ⟨anchor,conn,tree,reg⟩ := canonical_right_facts below a
    obtain ⟨ht,hc⟩ := horizontal_raw_facts edge below conn tree anchor reg
    have size := horizontal_raw_card edge t (fun p hp => (reg p hp).1)
    rw [canonical_right_card, (rooted_shape_facts a).1] at size
    refine normalizedHalf _ (swapRaw s) (orientedParameter true edge) ?_
      (diag_image_connected hc 0) (diag_image_tree ht 0) (oriented_stable true edge t)
    rw [swapRaw,Finset.card_image_of_injective _ (diag_involutive 0).injective]
    cases edge <;> dsimp at size ⊢ <;> omega

private theorem oriented_fixed_shape {k : ℕ} (vertical edge below : Bool) (a : RootedNE k) :
    (orientedFixed vertical edge below a).1.1 =
      norm37 (orientedRaw vertical edge (canonicalRight below a.1.1)) := by
  cases vertical <;> rfl

private abbrev SideCode (k : ℕ) := RootedNE k ⊕ {a : RootedNE k // ¬ Straight a.1.1}

private def sideBelow {k : ℕ} : SideCode k → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

private def sideRoot {k : ℕ} : SideCode k → RootedNE k
  | Sum.inl a => a
  | Sum.inr a => a.1

private abbrev OrientedCode (k : ℕ) := Bool × SideCode k

private noncomputable def orientedDecode (k : ℕ) (edge : Bool) (a : OrientedCode k) :
    HalfFixed (2*k + if edge then 1 else 2) :=
  orientedFixed a.1 edge (sideBelow a.2) (sideRoot a.2)

private theorem side_region (k : ℕ) (a : SideCode k) :
    ∀ p ∈ canonicalRight (sideBelow a) (sideRoot a).1.1, 1 ≤ p.1 ∧
      if sideBelow a then p.2 ≤ 0 else 0 ≤ p.2 :=
  (canonical_right_facts (sideBelow a) (sideRoot a)).2.2.2

private theorem side_code_inj (k : ℕ) : Function.Injective
    (fun a : SideCode k => canonicalRight (sideBelow a) (sideRoot a).1.1) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (Subtype.ext (Subtype.ext (canonical_right_injective false h)))
  · have eq : canonicalRight false a.1.1 = canonicalRight true b.1.1.1 := h
    have straight : Straight (canonicalRight true b.1.1.1) := by
      intro p hp
      have hs := ((canonical_right_facts true b.1).2.2.2 p hp).2
      have hu := ((canonical_right_facts false a).2.2.2 p (eq.symm ▸ hp)).2
      change p.2 ≤ 0 at hs
      change 0 ≤ p.2 at hu
      omega
    exact (b.2 ((canonical_right_straight true b.1).mp straight)).elim
  · have eq : canonicalRight true a.1.1.1 = canonicalRight false b.1.1 := h
    have straight : Straight (canonicalRight true a.1.1.1) := by
      intro p hp
      have hs := ((canonical_right_facts true a.1).2.2.2 p hp).2
      have hu := ((canonical_right_facts false b).2.2.2 p (eq ▸ hp)).2
      change p.2 ≤ 0 at hs
      change 0 ≤ p.2 at hu
      omega
    exact (a.2 ((canonical_right_straight true a.1).mp straight)).elim
  · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (Subtype.ext
      (canonical_right_injective true h))))

private theorem extract_oriented (vertical edge : Bool) (t : Shape37)
    (bounds : ∀ p ∈ t, 1 ≤ p.1) :
    rightHalf (if vertical then swapRaw (orientedRaw vertical edge t)
      else orientedRaw vertical edge t) (0,0) = t := by
  cases vertical
  · exact extract_horizontal_raw edge t bounds
  · change rightHalf (swapRaw (swapRaw (horizontalRaw edge t))) (0,0) = t
    rw [swap_involution (horizontalRaw edge t)]
    exact extract_horizontal_raw edge t bounds

private theorem horizontal_cell_neighbors (t : Shape37) (hs : (1,0) ∈ t)
    (hn : ∀ p ∈ t, 1 ≤ p.1) :
    (1,0) ∈ horizontalRaw false t ∧ ((0,1) ∉ horizontalRaw false t) := by
  refine ⟨(horizontal_mem _ _ _).mpr (Or.inr (Or.inl hs)),?_⟩
  intro hp
  rw [horizontal_mem] at hp
  rcases hp with ⟨_,h⟩ | h | h
  · simp at h
  · have hh := hn _ h
    omega
  · have hh := hn _ h
    dsimp [horizontalParameter,halfAbout] at hh
    omega

private theorem oriented_inj (k : ℕ) (edge : Bool) : Function.Injective (orientedDecode k edge) := by
  rintro ⟨v,a⟩ ⟨w,b⟩ he
  let t := canonicalRight (sideBelow a) (sideRoot a).1.1
  let u := canonicalRight (sideBelow b) (sideRoot b).1.1
  let s := orientedRaw v edge t
  let r := orientedRaw w edge u
  have eq : norm37 s = norm37 r := by
    have h := congrArg (fun p : HalfFixed _ => p.1.1) he
    change (orientedFixed v edge (sideBelow a) (sideRoot a)).1.1 =
      (orientedFixed w edge (sideBelow b) (sideRoot b)).1.1 at h
    rw [oriented_fixed_shape,oriented_fixed_shape] at h
    exact h
  have anchors : (1,0) ∈ t ∧ (1,0) ∈ u :=
    ⟨(canonical_right_facts _ (sideRoot a)).1,(canonical_right_facts _ (sideRoot b)).1⟩
  have sNon : s.Nonempty := by
    have h := (horizontal_mem edge t (1,0)).mpr (Or.inr (Or.inl anchors.1))
    cases v
    · exact ⟨_,h⟩
    · exact ⟨_,Finset.mem_image_of_mem (diag 0) h⟩
  have hs := oriented_stable v edge t
  have hr := oriented_stable w edge u
  have ori : v = w := by
    cases edge
    · have common : s = r := norm_inj_at_half_param sNon
        (show ∀ p ∈ s, halfAbout (0,0) p ∈ s from by cases v <;> exact hs)
        (show ∀ p ∈ r, halfAbout (0,0) p ∈ r from by cases w <;> exact hr) eq
      have nt := horizontal_cell_neighbors t anchors.1 (fun p hp => (side_region k a p hp).1)
      have nu := horizontal_cell_neighbors u anchors.2 (fun p hp => (side_region k b p hp).1)
      cases v <;> cases w
      · rfl
      · have c : horizontalRaw false t = swapRaw (horizontalRaw false u) := common
        exact (nu.2 ((swap_mem _ _).mp (c ▸ nt.1))).elim
      · have c : swapRaw (horizontalRaw false t) = horizontalRaw false u := common
        exact (nt.2 ((swap_mem _ _).mp (c.symm ▸ nu.1))).elim
      · rfl
    · obtain ⟨d,hd,hparam⟩ := half_params_of_norm_eq sNon hs hr eq
      have hx := congrArg Prod.fst hparam
      cases v <;> cases w <;> dsimp [movedParameter,orientedParameter,horizontalParameter] at hx
      · rfl
      · omega
      · omega
      · rfl
  subst w
  have hSame : s = r := norm_inj_at_half_param sNon hs hr eq
  have ht := congrArg (fun s => rightHalf (if v then swapRaw s else s) (0,0)) hSame
  change rightHalf (if v then swapRaw (orientedRaw v edge t) else orientedRaw v edge t) (0,0) =
    rightHalf (if v then swapRaw (orientedRaw v edge u) else orientedRaw v edge u) (0,0) at ht
  rw [extract_oriented v edge t (fun p hp => (side_region k a p hp).1),
    extract_oriented v edge u (fun p hp => (side_region k b p hp).1)] at ht
  exact congrArg (Prod.mk v) (side_code_inj k ht)

private theorem horizontal_code (edge : Bool) {k : ℕ} {s : Shape37} {c : Cell37}
    (hc : c ∈ s) (east : (c.1+1,c.2) ∈ s) (ht : tree37 s) (conn : (cellGraph s).Connected)
    (stable : ∀ p ∈ s, halfAbout (movedParameter c (horizontalParameter edge)) p ∈ s)
    (axis : edge = false → ∀ p ∈ s, p.1 = c.1 → p = c)
    (card : (rightHalf s c).card = k+1) :
    ∃ a : SideCode k,
      norm37 (horizontalRaw edge (canonicalRight (sideBelow a) (sideRoot a).1.1)) = norm37 s := by
  obtain ⟨below,r,non,eq⟩ := horizontal_norm_form edge hc east ht conn stable axis card
  cases below
  · exact ⟨Sum.inl r,eq⟩
  · exact ⟨Sum.inr ⟨r,non rfl⟩,eq⟩

private theorem swap_horizontal_edge {s : Shape37} (h : VerticallyCenteredHalf s) :
    HorizontallyCenteredHalf (swapRaw s) := by
  obtain ⟨c,hc,hedge,stable⟩ := h
  refine ⟨(c.2,c.1),(swap_mem _ _).mpr hc,(swap_mem _ _).mpr hedge,?_⟩
  exact swap_stable stable

private theorem horizontal_even_norm {s : Shape37} {k : ℕ}
    (center : HorizontallyCenteredHalf s) (ht : tree37 s) (conn : (cellGraph s).Connected)
    (size : s.card = 2*k+2) :
    ∃ a : SideCode k,
      norm37 (horizontalRaw true (canonicalRight (sideBelow a) (sideRoot a).1.1)) = norm37 s := by
  obtain ⟨c,hc,east,stable⟩ := center
  have hStable : ∀ p ∈ s, halfAbout (movedParameter c (horizontalParameter true)) p ∈ s := by
    simpa [movedParameter,horizontalParameter,add_comm] using stable
  have hr := half_right_size_edge c stable
  exact horizontal_code true hc east ht conn hStable (by simp) (by omega)

private theorem oriented_even_surj (k : ℕ) : Function.Surjective (orientedDecode k true) := by
  classical
  intro a
  let s := a.1.1
  have ha : s ∈ eligibleShapes (2*k+1) := a.1.2
  obtain ⟨hf,ht⟩ := Finset.mem_filter.mp ha
  obtain ⟨sz,conn⟩ := fixed_shape hf
  have norm := fixed_shape_normalized hf
  have hcenter := half_center_of_even_size (show (2*k+1)%2 ≠ 0 by omega) a
  rcases hcenter with hcenter | hcenter
  · obtain ⟨side,hside⟩ := horizontal_even_norm hcenter ht conn sz
    refine ⟨(false,side),Subtype.ext (Subtype.ext ?_)⟩
    rw [show (orientedDecode k true (false,side)).1.1 =
        norm37 (horizontalRaw true (canonicalRight (sideBelow side) (sideRoot side).1.1)) from rfl]
    exact hside.trans norm
  · let r := swapRaw s
    have size : r.card = 2*k+2 := by
      change (s.image (diag 0)).card = _
      rw [Finset.card_image_of_injective _ (diag_involutive 0).injective]
      exact sz
    obtain ⟨side,hside⟩ := horizontal_even_norm (swap_horizontal_edge hcenter)
      (diag_image_tree ht 0) (diag_image_connected conn 0) size
    let raw := horizontalRaw true (canonicalRight (sideBelow side) (sideRoot side).1.1)
    have e : norm37 raw = norm37 (swapRaw s) := hside
    have hroot : (1,0) ∈ raw := (horizontal_mem _ _ _).mpr
      (Or.inr (Or.inl ((canonical_right_facts (sideBelow side) (sideRoot side)).1)))
    have e' := swap_norm_eq ⟨(1,0),hroot⟩ e
    rw [swap_involution s] at e'
    refine ⟨(true,side),Subtype.ext (Subtype.ext ?_)⟩
    change (orientedFixed true true _ _).1.1 = s
    rw [oriented_fixed_shape]
    exact e'.trans norm

private theorem straight_card (k : ℕ) : Nat.card {a : RootedNE k // Straight a.1.1} = 1 := by
  let a : RootedNE k := rootedFromShape k (rootArms k 0) (by rw [rootArms_card,add_zero])
    (by
      have h : tree37 (rootArms k 0) := by
        refine ⟨?_,?_,?_⟩
        · intro p hp q hq he hl
          rw [mem_rootArms] at hp hq
          omega
        · intro p hp q hq he hl
          rw [mem_rootArms] at hp hq ⊢
          dsimp
          omega
        · intro p hp he hn
          rw [mem_rootArms] at hp hn
          dsimp at hn
          omega
      exact h)
    (rootArms_connected _ _) (rootArms_root _ _) (fun p hp => by
      have h := (mem_rootArms _ _ _).mp hp
      omega)
  have hstraight : Straight a.1.1 := by
    intro p hp
    have h := (mem_rootArms _ _ _).mp hp
    omega
  refine Nat.card_eq_one_iff_exists.mpr ⟨⟨a,hstraight⟩,fun b => ?_⟩
  let s := b.1.1.1
  have hn : s.Nonempty := ⟨(0,0),b.1.2⟩
  let x := (s.image Prod.fst).max' (hn.image _)
  have maxX (p : Cell37) (hp : p ∈ s) : p.1 ≤ x :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  obtain ⟨p,hp,e⟩ := Finset.mem_image.mp (show x ∈ s.image Prod.fst from Finset.max'_mem _ _)
  have hx : 0 ≤ x := maxX (0,0) b.1.2
  have right : (x,0) ∈ s := (show p = (x,0) from Prod.ext e (b.2 p hp)) ▸ hp
  obtain ⟨hcard,conn,ht,reg⟩ := rooted_shape_facts b.1
  have full : s = horizontalSegment 0 x := by
    ext q
    rw [mem_horizontal]
    constructor
    · intro hq
      exact ⟨b.2 q hq,(reg q hq).1,maxX _ hq⟩
    · rintro ⟨he,lo,hi⟩
      have h := row_interval ht b.1.2 right lo hi
      exact (show (q.1,0) = q from Prod.ext rfl he.symm) ▸ h
  have size : s.card = k+1 := hcard
  rw [full,horizontal_card _ _ hx] at size
  have he : x = k := by omega
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  change s = rootArms k 0
  rw [full,he]
  ext q
  rw [mem_rootArms,mem_horizontal]
  constructor
  · exact Or.inl
  · rintro (h | ⟨h,lo,hi⟩)
    · exact h
    · exact ⟨by omega,by omega,by omega⟩

private theorem oriented_code_card (k : ℕ) :
    Nat.card (OrientedCode k) = 4*Nat.card (RootedNE k) - 2 := by
  classical
  let P : RootedNE k → Prop := fun a => Straight a.1.1
  have trueCard : Fintype.card {a // P a} = 1 := by
    rw [← Nat.card_eq_fintype_card]
    exact straight_card k
  have falseCard := Fintype.card_subtype_compl P
  rw [trueCard] at falseCard
  have enough : 1 ≤ Fintype.card (RootedNE k) := by
    have h := Fintype.card_le_of_injective (fun x : {a // P a} => x.val) Subtype.val_injective
    omega
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_bool]
  change 2 * Fintype.card (RootedNE k ⊕ {a // ¬ P a}) = _
  rw [Fintype.card_sum,falseCard,Nat.card_eq_fintype_card]
  omega

theorem half_fixed_count_even_size (k : ℕ) :
    (fixedCount (2*k+1) (r 2) : ℤ) = half (2*k+1) := by
  classical
  let e := Equiv.ofBijective (orientedDecode k true) ⟨oriented_inj k true,oriented_even_surj k⟩
  have he := Nat.card_congr e
  change (Nat.card (HalfFixed (2*k+1)) : ℤ) = _
  change Nat.card (OrientedCode k) = Nat.card (HalfFixed (2*k+1)) at he
  rw [← he,oriented_code_card,rooted_ne_count]
  have hk1 : k+1 ≤ 2^(k+1) := (Nat.lt_pow_self (by decide : 1<2) : k+1 < 2^(k+1)).le
  have hk2 : 2 ≤ 4*(2^(k+1)-(k+1)) := by
    have h := (Nat.lt_pow_self (by decide : 1<2) : k+1 < 2^(k+1))
    omega
  have hi : (2*k+1)%2 ≠ 0 := by omega
  have hdiv : (2*k+1)/2 = k := by omega
  simp only [half,ite_eq_right hi,hdiv,Nat.cast_sub hk1,Nat.cast_sub hk2,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ (2 : ℤ) (k+2),pow_succ (2 : ℤ) (k+1)]
  ring

private theorem opposite_neighbors {s : Shape37} {c : Cell37}
    (h : ∀ p ∈ s, halfAbout (2*c.1,2*c.2) p ∈ s) :
    ((c.1+1,c.2) ∈ s ↔ (c.1-1,c.2) ∈ s) ∧
      ((c.1,c.2+1) ∈ s ↔ (c.1,c.2-1) ∈ s) := by
  constructor <;> constructor <;> intro hp
  · have e : halfAbout (2*c.1,2*c.2) (c.1+1,c.2) = (c.1-1,c.2) :=
      Prod.ext (by dsimp [halfAbout]; omega) (by dsimp [halfAbout]; omega)
    exact e ▸ h _ hp
  · have e : halfAbout (2*c.1,2*c.2) (c.1-1,c.2) = (c.1+1,c.2) :=
      Prod.ext (by dsimp [halfAbout]; omega) (by dsimp [halfAbout]; omega)
    exact e ▸ h _ hp
  · have e : halfAbout (2*c.1,2*c.2) (c.1,c.2+1) = (c.1,c.2-1) :=
      Prod.ext (by dsimp [halfAbout]; omega) (by dsimp [halfAbout]; omega)
    exact e ▸ h _ hp
  · have e : halfAbout (2*c.1,2*c.2) (c.1,c.2-1) = (c.1,c.2+1) :=
      Prod.ext (by dsimp [halfAbout]; omega) (by dsimp [halfAbout]; omega)
    exact e ▸ h _ hp

private theorem half_center_has_pair {s : Shape37} {c : Cell37} (hc : c ∈ s)
    (conn : (cellGraph s).Connected) (size : 1 < s.card)
    (stable : ∀ p ∈ s, halfAbout (2*c.1,2*c.2) p ∈ s) :
    (c.1+1,c.2) ∈ s ∨ (c.1,c.2+1) ∈ s := by
  have ne : ∃ p ∈ s, p ≠ c := by
    by_contra! hn
    have sub : s ⊆ {c} := by
      intro p hp
      simpa using hn p hp
    have h := Finset.card_le_card sub
    simp at h
    omega
  obtain ⟨p,hp,hne⟩ := ne
  let u : ↑(s : Set Cell37) := ⟨c,hc⟩
  let v : ↑(s : Set Cell37) := ⟨p,hp⟩
  obtain ⟨walk,_⟩ := conn.exists_isPath u v
  have hnil : ¬ walk.Nil := Walk.not_nil_of_ne (fun h => hne (congrArg Subtype.val h).symm)
  have h := (opposite_neighbors stable)
  have adj : latticeAdj c walk.snd.1 := walk.adj_snd hnil
  have hs : walk.snd.1 ∈ s := walk.snd.2
  rcases adj with ha | ha | ha | ha
  · exact Or.inl ((show walk.snd.1 = (c.1+1,c.2) from Prod.ext ha.1 ha.2) ▸ hs)
  · exact Or.inl (h.1.mpr ((show walk.snd.1 = (c.1-1,c.2) from Prod.ext ha.1 ha.2) ▸ hs))
  · exact Or.inr ((show walk.snd.1 = (c.1,c.2+1) from Prod.ext ha.1 ha.2) ▸ hs)
  · exact Or.inr (h.2.mpr ((show walk.snd.1 = (c.1,c.2-1) from Prod.ext ha.1 ha.2) ▸ hs))

private theorem odd_horizontal_norm {s : Shape37} {c : Cell37} {k : ℕ}
    (hc : c ∈ s) (east : (c.1+1,c.2) ∈ s) (nn : (c.1,c.2+1) ∉ s)
    (stable : ∀ p ∈ s, halfAbout (2*c.1,2*c.2) p ∈ s)
    (ht : tree37 s) (conn : (cellGraph s).Connected) (size : s.card = 2*k+3) :
    ∃ a : SideCode k,
      norm37 (horizontalRaw false (canonicalRight (sideBelow a) (sideRoot a).1.1)) = norm37 s := by
  have ns : (c.1,c.2-1) ∉ s := fun h => nn ((opposite_neighbors stable).2.mpr h)
  have line := vertical_line_singleton c hc ht nn ns
  have hStable : ∀ p ∈ s, halfAbout (movedParameter c (horizontalParameter false)) p ∈ s := by
    simpa [movedParameter,horizontalParameter] using stable
  have halfSize := half_right_size_cell c hc line stable
  exact horizontal_code false hc east ht conn hStable (fun _ => line) (by omega)

private def crossHalf (a b : ℕ) : Shape37 :=
  rootArms a b ∪ (rootArms a b).image (halfAbout (0,0))

private theorem cross_mem (a b : ℕ) (p : Cell37) :
    p ∈ crossHalf a b ↔
      (p.2 = 0 ∧ -(a : ℤ) ≤ p.1 ∧ p.1 ≤ a) ∨
      (p.1 = 0 ∧ -(b : ℤ) ≤ p.2 ∧ p.2 ≤ b) := by
  simp only [crossHalf,Finset.mem_union,half_image_mem,mem_rootArms,halfAbout]
  omega

private theorem crossHalf_card (a b : ℕ) : (crossHalf a b).card = 2*(a+b)+1 := by
  let u := rootArms a b
  have inter : u ∩ u.image (halfAbout (0,0)) = {(0,0)} := by
    ext p
    simp only [u,Finset.mem_inter,Finset.mem_singleton,half_image_mem,mem_rootArms,halfAbout]
    constructor
    · intro hp
      exact Prod.ext (by dsimp; omega) (by dsimp; omega)
    · rintro rfl
      dsimp
      omega
  have h := Finset.card_union_add_card_inter u (u.image (halfAbout (0,0)))
  rw [inter,Finset.card_singleton,Finset.card_image_of_injective _ (half_involutive _).injective,
    show u.card = a+b+1 from rootArms_card _ _] at h
  change (crossHalf a b).card+1 = _ at h
  omega

private theorem crossHalf_tree (a b : ℕ) : tree37 (crossHalf a b) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp q hq he hl
    rw [cross_mem] at hp hq ⊢
    dsimp
    omega
  · intro p hp q hq he hl
    rw [cross_mem] at hp hq ⊢
    dsimp
    omega
  · intro p hp he hn hd
    rw [cross_mem] at hp he hn hd
    dsimp at *
    omega

private theorem crossHalf_root (a b : ℕ) : (0,0) ∈ crossHalf a b :=
  Finset.mem_union_left _ (rootArms_root a b)

private theorem crossHalf_conn (a b : ℕ) : (cellGraph (crossHalf a b)).Connected :=
  share_cell_connected (rootArms_connected a b) (halfImage_conn _ (rootArms_connected a b))
    (rootArms_root a b) ((half_image_mem _ _ _).mpr (rootArms_root a b))

private theorem crossHalf_stable (a b : ℕ) :
    ∀ p ∈ crossHalf a b, halfAbout (0,0) p ∈ crossHalf a b := by
  intro p hp
  rw [cross_mem] at hp ⊢
  dsimp [halfAbout]
  omega

private noncomputable def crossFixed (k : ℕ) (i : Fin k) : HalfFixed (2*k+2) := by
  let a := i.val+1
  let b := k-i.val
  refine normalizedHalf _ (crossHalf a b) (0,0) ?_ (crossHalf_conn a b) (crossHalf_tree a b)
    (crossHalf_stable a b)
  have h := i.isLt
  rw [crossHalf_card]
  dsimp [a,b]
  omega

private theorem crossHasTwoNeighbors (k : ℕ) (i : Fin k) :
    (1,0) ∈ crossHalf (i.val+1) (k-i.val) ∧
      (0,1) ∈ crossHalf (i.val+1) (k-i.val) := by
  have h := i.isLt
  exact ⟨(cross_mem _ _ _).mpr (Or.inl ⟨rfl,by dsimp; omega,by dsimp; omega⟩),
    (cross_mem _ _ _).mpr (Or.inr ⟨rfl,by dsimp; omega,by dsimp; omega⟩)⟩

private theorem crossHalf_inj (k : ℕ) : Function.Injective (crossFixed k) := by
  intro i j e
  have hEq : norm37 (crossHalf (i.val+1) (k-i.val)) = norm37 (crossHalf (j.val+1) (k-j.val)) :=
    congrArg (fun a : HalfFixed (2*k+2) => a.1.1) e
  have h := norm_inj_at_half_param ⟨(0,0), crossHalf_root _ _⟩
    (crossHalf_stable _ _) (crossHalf_stable _ _) hEq
  have xBound (i j : Fin k)
      (h : crossHalf (i.val+1) (k-i.val) = crossHalf (j.val+1) (k-j.val)) : i.val ≤ j.val := by
    have e : (((i.val+1 : ℕ) : ℤ),0) ∈ crossHalf (i.val+1) (k-i.val) := by
      rw [cross_mem]
      dsimp
      omega
    rw [h,cross_mem] at e
    dsimp at e
    omega
  exact Fin.ext (le_antisymm (xBound i j h) (xBound j i h.symm))

private theorem cross_norm_from_neighbors {s : Shape37} {c : Cell37} {k : ℕ}
    (hc : c ∈ s) (east : (c.1+1,c.2) ∈ s) (north : (c.1,c.2+1) ∈ s)
    (stable : ∀ p ∈ s, halfAbout (2*c.1,2*c.2) p ∈ s)
    (ht : tree37 s) (conn : (cellGraph s).Connected) (size : s.card = 2*k+3) :
    ∃ i : Fin k, norm37 (crossHalf (i.val+1) (k-i.val)) = norm37 s := by
  let d : Cell37 := (2*c.1,2*c.2)
  have south := (opposite_neighbors stable).2.mp north
  have right (p : Cell37) (hp : p ∈ s) (hx : c.1 ≤ p.1) : p.1 = c.1 ∨ p.2 = c.2 := by
    by_cases hy : c.2 ≤ p.2
    · exact arms_above_split ht conn hc hp east north hx hy
    · exact diagonal_when_four_arms hc hp ht conn east south hx (by omega)
  have axes (p : Cell37) (hp : p ∈ s) : p.1 = c.1 ∨ p.2 = c.2 := by
    by_cases h : c.1 ≤ p.1
    · exact right p hp h
    · have h' := right (halfAbout d p) (stable p hp) (by dsimp [d,halfAbout]; omega)
      dsimp [d,halfAbout] at h'
      omega
  have hn : s.Nonempty := ⟨c,hc⟩
  let x := (s.image Prod.fst).max' (hn.image _)
  let y := (s.image Prod.snd).max' (hn.image _)
  have hX (p : Cell37) (hp : p ∈ s) : p.1 ≤ x :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  have hY (p : Cell37) (hp : p ∈ s) : p.2 ≤ y :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  have xp : c.1+1 ≤ x := hX _ east
  have yp : c.2+1 ≤ y := hY _ north
  have e : (x,c.2) ∈ s := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (show x ∈ s.image Prod.fst from Finset.max'_mem _ _)
    have es : p.2 = c.2 := (axes p hp).resolve_left (by omega)
    exact (show p = (x,c.2) from Prod.ext he es) ▸ hp
  have n : (c.1,y) ∈ s := by
    obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (show y ∈ s.image Prod.snd from Finset.max'_mem _ _)
    have es : p.1 = c.1 := (axes p hp).resolve_right (by omega)
    exact (show p = (c.1,y) from Prod.ext es he) ▸ hp
  have w : (2*c.1-x,c.2) ∈ s := by
    have h := stable _ e
    have eq : halfAbout d (x,c.2) = (2*c.1-x,c.2) :=
      Prod.ext rfl (by dsimp [d,halfAbout]; omega)
    rwa [eq] at h
  have bot : (c.1,2*c.2-y) ∈ s := by
    have h := stable _ n
    have eq : halfAbout d (c.1,y) = (c.1,2*c.2-y) :=
      Prod.ext (by dsimp [d,halfAbout]; omega) rfl
    rwa [eq] at h
  let a := (x-c.1).toNat
  let b := (y-c.2).toNat
  have ea : (a : ℤ) = x-c.1 := by dsimp [a]; omega
  have eb : (b : ℤ) = y-c.2 := by dsimp [b]; omega
  have shape : translate37 c (crossHalf a b) = s := by
    ext p
    rw [mem_translate,cross_mem]
    dsimp
    constructor
    · rintro (⟨hy,lo,hi⟩ | ⟨hx,lo,hi⟩)
      · have hm := row_interval ht w e (show 2*c.1-x ≤ p.1 by omega) (show p.1 ≤ x by omega)
        exact (show (p.1,c.2) = p from Prod.ext rfl (by omega)) ▸ hm
      · have hm := col_interval ht bot n (show 2*c.2-y ≤ p.2 by omega) (show p.2 ≤ y by omega)
        exact (show (c.1,p.2) = p from Prod.ext (by omega) rfl) ▸ hm
    · intro hp
      have maxX := hX p hp
      have maxY := hY p hp
      have minX := hX (halfAbout d p) (stable p hp)
      have minY := hY (halfAbout d p) (stable p hp)
      dsimp [halfAbout,d] at minX minY
      rcases axes p hp with h | h
      · exact Or.inr ⟨by omega,by omega,by omega⟩
      · exact Or.inl ⟨by omega,by omega,by omega⟩
  have sz := size
  rw [← shape,translate37,Finset.card_image_of_injective _ (move_injective _),crossHalf_card] at sz
  let i : Fin k := ⟨a-1,by omega⟩
  have e₁ : i.val+1 = a := by dsimp [i]; omega
  have e₂ : k-i.val = b := by dsimp [i]; omega
  refine ⟨i,?_⟩
  have nonempty : (crossHalf a b).Nonempty := ⟨(0,0),crossHalf_root _ _⟩
  rw [e₁,e₂,← shape,norm_translate _ nonempty]

private abbrev OddCode (k : ℕ) := OrientedCode k ⊕ Fin k

private noncomputable def oddDecode (k : ℕ) : OddCode k → HalfFixed (2*k+2)
  | Sum.inl a => orientedDecode k false a
  | Sum.inr i => crossFixed k i

private theorem cross_ne_oriented (k : ℕ) (i : Fin k) (a : OrientedCode k) :
    crossFixed k i ≠ orientedDecode k false a := by
  intro e
  let t := canonicalRight (sideBelow a.2) (sideRoot a.2).1.1
  have h := congrArg (fun p : HalfFixed _ => p.1.1) e
  change norm37 (crossHalf (i.val+1) (k-i.val)) =
    (orientedFixed a.1 false (sideBelow a.2) (sideRoot a.2)).1.1 at h
  rw [oriented_fixed_shape] at h
  have hs := oriented_stable a.1 false t
  have rect : ∀ p ∈ orientedRaw a.1 false t, halfAbout (0,0) p ∈ orientedRaw a.1 false t := by
    rcases a with ⟨v,b⟩
    cases v <;> exact hs
  have equal := norm_inj_at_half_param ⟨(0,0),crossHalf_root _ _⟩
    (crossHalf_stable _ _) rect h
  have anchor := (canonical_right_facts (sideBelow a.2) (sideRoot a.2)).1
  have hh := horizontal_cell_neighbors t anchor (fun p hp => (side_region k a.2 p hp).1)
  obtain ⟨hE,hN⟩ := crossHasTwoNeighbors k i
  rcases a with ⟨v,b⟩
  cases v
  · change crossHalf (i.val+1) (k-i.val) = horizontalRaw false t at equal
    exact hh.2 (equal ▸ hN)
  · change crossHalf (i.val+1) (k-i.val) = swapRaw (horizontalRaw false t) at equal
    exact hh.2 ((swap_mem _ _).mp (equal ▸ hE))

private theorem odd_decode_inj (k : ℕ) : Function.Injective (oddDecode k) := by
  intro a b e
  rcases a with a | a <;> rcases b with b | b
  · exact congrArg Sum.inl (oriented_inj k false e)
  · exact (cross_ne_oriented k b a e.symm).elim
  · exact (cross_ne_oriented k a b e).elim
  · exact congrArg Sum.inr (crossHalf_inj k e)

private theorem odd_decode_surj (k : ℕ) : Function.Surjective (oddDecode k) := by
  classical
  intro a
  let s := a.1.1
  have ha : s ∈ eligibleShapes (2*k+2) := a.1.2
  obtain ⟨hf,ht⟩ := Finset.mem_filter.mp ha
  obtain ⟨sz,conn⟩ := fixed_shape hf
  have norm := fixed_shape_normalized hf
  obtain ⟨c,hc,stable⟩ := half_center_of_odd_size (show (2*k+2)%2 = 0 by omega) a
  have big : 1 < s.card := by rw [sz]; omega
  have pairs := half_center_has_pair (show c ∈ s from hc) conn big stable
  by_cases east : (c.1+1,c.2) ∈ s
  · by_cases north : (c.1,c.2+1) ∈ s
    · obtain ⟨i,hi⟩ := cross_norm_from_neighbors hc east north stable ht conn sz
      exact ⟨Sum.inr i, Subtype.ext (Subtype.ext (hi.trans norm))⟩
    · obtain ⟨i,hi⟩ := odd_horizontal_norm hc east north stable ht conn sz
      exact ⟨Sum.inl (false,i),Subtype.ext (Subtype.ext (hi.trans norm))⟩
  · let r := swapRaw s
    let d : Cell37 := (c.2,c.1)
    have hd : d ∈ r := (swap_mem _ _).mpr hc
    have he : (d.1+1,d.2) ∈ r := (swap_mem _ _).mpr (pairs.resolve_left east)
    have hn : (d.1,d.2+1) ∉ r := fun h => east ((swap_mem _ _).mp h)
    have hStable : ∀ p ∈ r, halfAbout (2*d.1,2*d.2) p ∈ r := swap_stable stable
    have hcard : r.card = 2*k+3 := by
      change (s.image (diag 0)).card = _
      rw [Finset.card_image_of_injective _ (diag_involutive 0).injective]
      exact sz
    obtain ⟨side,hs⟩ := odd_horizontal_norm hd he hn hStable
      (diag_image_tree ht 0) (diag_image_connected conn 0) hcard
    let t := canonicalRight (sideBelow side) (sideRoot side).1.1
    let raw := horizontalRaw false t
    have hroot : (1,0) ∈ raw := (horizontal_mem _ _ _).mpr
      (Or.inr (Or.inl ((canonical_right_facts (sideBelow side) (sideRoot side)).1)))
    have eq := swap_norm_eq ⟨(1,0),hroot⟩ hs
    change norm37 (swapRaw raw) = norm37 (swapRaw (swapRaw s)) at eq
    rw [swap_involution s] at eq
    refine ⟨Sum.inl (true,side),Subtype.ext (Subtype.ext ?_)⟩
    change (orientedFixed true false _ _).1.1 = s
    rw [oriented_fixed_shape]
    exact eq.trans norm

private theorem half_odd_card (k : ℕ) :
    Nat.card (HalfFixed (2*k+2)) = (4*Nat.card (RootedNE k)-2)+k := by
  classical
  have r := Nat.card_congr (Equiv.ofBijective (oddDecode k) ⟨odd_decode_inj k,odd_decode_surj k⟩)
  rw [← r,Nat.card_eq_fintype_card,Fintype.card_sum,Fintype.card_fin,← Nat.card_eq_fintype_card,
    oriented_code_card]

theorem half_fixed_count_odd_size (k : ℕ) :
    (fixedCount (2*k+2) (r 2) : ℤ) = half (2*k+2) := by
  change (Nat.card (HalfFixed (2*k+2)) : ℤ) = _
  rw [half_odd_card,rooted_ne_count]
  have hk1 : k+1 ≤ 2^(k+1) := (Nat.lt_pow_self (by decide : 1<2) : k+1 < 2^(k+1)).le
  have hk2 : 2 ≤ 4*(2^(k+1)-(k+1)) := by
    have h := (Nat.lt_pow_self (by decide : 1<2) : k+1 < 2^(k+1))
    omega
  have hi : (2*k+2)%2 = 0 := by omega
  have hdiv : (2*k+2)/2 = k+1 := by omega
  simp only [half,ite_eq_left hi,hdiv,Nat.cast_sub hk1,Nat.cast_sub hk2,
    Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [pow_succ (2 : ℤ) (k+1+1),pow_succ (2 : ℤ) (k+1)]
  ring

private theorem half_singleton_card : Nat.card (HalfFixed 0) = 1 := by
  let a : HalfFixed 0 := normalizedHalf 0 (crossHalf 0 0) (0,0) (crossHalf_card 0 0)
    (crossHalf_conn 0 0) (crossHalf_tree 0 0) (crossHalf_stable 0 0)
  have k (b : HalfFixed 0) : b.1.1 = {(0,0)} := by
    classical
    have h : b.1.1 ∈ eligibleShapes 0 := b.1.2
    simpa [fixed37] using (Finset.mem_filter.mp h).1
  exact Nat.card_eq_one_iff_exists.mpr ⟨a,fun b =>
    Subtype.ext (Subtype.ext ((k b).trans (k a).symm))⟩

/-- The half-turn count in the Burnside calculation, at every size. -/
theorem half_fixed_count (k : ℕ) : (fixedCount k (r 2) : ℤ) = half k := by
  by_cases hk : k % 2 = 0
  · cases hm : k/2 with
    | zero =>
      have he : k = 0 := by omega
      rw [he]
      change (Nat.card (HalfFixed 0) : ℤ) = 1
      rw [half_singleton_card]
      rfl
    | succ n =>
      have he : k = 2*n+2 := by omega
      rw [he]
      exact half_fixed_count_odd_size n
  · have he : k = 2*(k/2)+1 := by omega
    conv_lhs => rw [he]
    conv_rhs => rw [he]
    exact half_fixed_count_even_size (k/2)

end PolyominoCount
