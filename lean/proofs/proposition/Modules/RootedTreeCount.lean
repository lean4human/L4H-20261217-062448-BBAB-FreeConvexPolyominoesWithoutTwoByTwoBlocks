import DirectedCellTrees
import AxisReflectionCount
import Mathlib.Data.Int.Interval

namespace PolyominoCount

open SimpleGraph

theorem tree_filter_east {s : Shape37} (ht : tree37 s) (x : ℤ) :
    tree37 (s.filter fun p => x ≤ p.1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq hcol hlt
    obtain ⟨hps,hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨ht.1 p hps q (Finset.mem_filter.mp hq).1 hcol hlt,hp'⟩
  · intro p hp q hq hrow hlt
    obtain ⟨hps,hp'⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨ht.2.1 p hps q (Finset.mem_filter.mp hq).1 hrow hlt,
      by dsimp; omega⟩
  · intro p hp he hn hen
    exact ht.2.2 p (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hen).1

theorem connected_filter_east {s : Shape37} (ht : tree37 s)
    (conn : (cellGraph s).Connected) (x : ℤ) (hn : (s.filter fun p => x ≤ p.1).Nonempty) :
    (cellGraph (s.filter fun p => x ≤ p.1)).Connected := by
  let t := s.filter fun p => x ≤ p.1
  have hpre : (cellGraph t).Preconnected := by
    intro p q
    obtain ⟨hps,hpx⟩ := Finset.mem_filter.mp p.2
    obtain ⟨hqs,hqx⟩ := Finset.mem_filter.mp q.2
    let pu : ↑(s : Set Cell37) := ⟨p.1,hps⟩
    let qu : ↑(s : Set Cell37) := ⟨q.1,hqs⟩
    obtain ⟨walk,hw⟩ := conn.exists_isPath pu qu
    let keep : Set ↑(s : Set Cell37) := {p | x ≤ p.1.1}
    have inside (a : ↑(s : Set Cell37)) (ha : a ∈ walk.support) : a ∈ keep := by
      have h := (support_rectangle ht hw.isTrail ha).1.1
      exact (le_min hpx hqx).trans h
    let map : (cellGraph s).induce keep →g cellGraph t := {
      toFun := fun a => ⟨a.1.1,Finset.mem_filter.mpr ⟨a.1.2,a.2⟩⟩
      map_rel' := fun h => h }
    exact ⟨(walk.induce keep inside).map map⟩
  have : Nonempty ↑(t : Set Cell37) := ⟨⟨hn.choose,hn.choose_spec⟩⟩
  exact ⟨hpre⟩

/-- Removing the root of a northeast tree with a single east child
leaves a connected convex tree rooted at that child. -/
theorem remove_root_east {s : Shape37}
    (root : (0,0) ∈ s) (east : (1,0) ∈ s) (north : (0,1) ∉ s)
    (ht : tree37 s) (conn : (cellGraph s).Connected)
    (region : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    let t := s.erase (0,0)
    (1,0) ∈ t ∧ (cellGraph t).Connected ∧ tree37 t ∧
      ∀ p ∈ t, 1 ≤ p.1 ∧ 0 ≤ p.2 := by
  have filt : s.erase (0,0) = s.filter fun p => 1 ≤ p.1 := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_filter]
    constructor
    · rintro ⟨hne,hp⟩
      obtain ⟨hx,hy⟩ := region p hp
      refine ⟨hp,?_⟩
      by_contra! h
      have eq : p.1 = 0 := by omega
      have hp' : (0,p.2) ∈ s := by simpa only [← eq,Prod.eta] using hp
      have hgt : 1 ≤ p.2 := by
        by_contra! hf
        exact hne (Prod.ext eq (by dsimp; omega))
      exact north (col_interval ht root hp' (by omega) hgt)
    · rintro ⟨hp,hge⟩
      exact ⟨fun heq => by
        have hz : p.1 = 0 := congrArg Prod.fst heq
        omega, hp⟩
  change (1,0) ∈ s.erase (0,0) ∧ _
  rw [filt]
  have he : (1,0) ∈ s.filter fun p => 1 ≤ p.1 :=
    Finset.mem_filter.mpr ⟨east,le_rfl⟩
  exact ⟨he, connected_filter_east ht conn 1 ⟨_,he⟩,tree_filter_east ht 1,
    fun p hp => ⟨(Finset.mem_filter.mp hp).2,(region p (Finset.mem_filter.mp hp).1).2⟩⟩

theorem insert_root_east_tree {s : Shape37}
    (east : (1,0) ∈ s) (ht : tree37 s)
    (region : ∀ p ∈ s, 1 ≤ p.1) :
    tree37 (insert (0,0) s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq eq lt
    rw [Finset.mem_insert] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · omega
    · have h := (region q hq)
      dsimp at eq
      omega
    · have h := (region p hp)
      dsimp at eq
      omega
    · exact Finset.mem_insert_of_mem (ht.1 p hp q hq eq lt)
  · intro p hp q hq eq lt
    rw [Finset.mem_insert] at hp hq
    rcases hp with rfl | hp <;> rcases hq with rfl | hq
    · omega
    · exact Finset.mem_insert_of_mem east
    · have h := (region p hp)
      dsimp at lt
      omega
    · exact Finset.mem_insert_of_mem (ht.2.1 p hp q hq eq lt)
  · intro p hp he hn hne
    rw [Finset.mem_insert] at hp he hn hne
    rcases hp with rfl | hp
    · rcases hn with hn | hn
      · simp at hn
      · have h := (region _ hn)
        dsimp at h
        omega
    · have hx := (region p hp)
      have isMember (q : Cell37) (hq : q = (0,0) ∨ q ∈ s) (hxq : p.1 ≤ q.1) : q ∈ s := by
        rcases hq with rfl | hh
        · dsimp at hxq
          omega
        · exact hh
      exact ht.2.2 p hp (isMember _ he (by dsimp; omega)) (isMember _ hn le_rfl)
        (isMember _ hne (by dsimp; omega))

/-- An eligible northeast tree rooted at the origin. Its size is `k + 1`. -/
abbrev RootedNE (k : ℕ) := {s : Eligible k // (0,0) ∈ s.1}

theorem rooted_shape_facts {k : ℕ} (a : RootedNE k) :
    a.1.1.card = k+1 ∧ (cellGraph a.1.1).Connected ∧ tree37 a.1.1 ∧
      ∀ p ∈ a.1.1, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
  obtain ⟨hcard,hconn,ht,hn⟩ := (mem_eligible_iff k _).mp a.1.2
  exact ⟨hcard,hconn,ht,(normalized_coordinate_bounds ⟨_,a.2⟩ hn).2.2⟩

noncomputable def rootedFromShape (k : ℕ) (s : Shape37)
    (hc : s.card = k+1) (ht : tree37 s) (hconn : (cellGraph s).Connected)
    (hroot : (0,0) ∈ s) (region : ∀ p ∈ s, 0 ≤ p.1 ∧ 0 ≤ p.2) :
    RootedNE k := by
  have hz : ∃ p ∈ s, p.1 = 0 := ⟨(0,0),hroot,rfl⟩
  have hy : ∃ p ∈ s, p.2 = 0 := ⟨(0,0),hroot,rfl⟩
  exact ⟨⟨s,(mem_eligible_iff k s).mpr ⟨hc,hconn,ht,normalized_of_zero_bounds hz hy region⟩⟩,hroot⟩

def growEast (s : Shape37) : Shape37 := insert (0,0) (translate37 (1,0) s)

noncomputable def rootedGrowEast (k : ℕ) (a : RootedNE k) : RootedNE (k+1) := by
  let t := translate37 (1,0) a.1.1
  obtain ⟨card,conn,ht,region⟩ := rooted_shape_facts a
  have anchor : (1,0) ∈ t := Finset.mem_image.mpr ⟨(0,0),a.2,rfl⟩
  have region' (p : Cell37) (hp : p ∈ t) : 1 ≤ p.1 ∧ 0 ≤ p.2 := by
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have h := region q hq
    dsimp [move37]
    omega
  have fresh : (0,0) ∉ t := fun h => by have e := (region' (0,0) h).1; omega
  refine rootedFromShape (k+1) (growEast a.1.1) ?_ ?_ ?_ (Finset.mem_insert_self _ _) ?_
  · change (insert (0,0) t).card = _
    rw [Finset.card_insert_of_notMem fresh]
    change (a.1.1.image (move37 (1,0))).card + 1 = _
    rw [Finset.card_image_of_injective _ (move_injective _), card]
  · exact insert_root_east_tree anchor (tree_translate ht _) (fun p hp => (region' p hp).1)
  · exact insert_connected (translate_connected conn _) anchor (Or.inl ⟨rfl,rfl⟩)
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact ⟨le_rfl,le_rfl⟩
    · obtain ⟨hx,hy⟩ := region' p h
      exact ⟨by omega,hy⟩

private def shrinkEast (s : Shape37) : Shape37 := translate37 (-1,0) (s.erase (0,0))

private noncomputable def rootedShrinkEast (k : ℕ) (a : RootedNE (k+1))
    (east : (1,0) ∈ a.1.1) (north : (0,1) ∉ a.1.1) : RootedNE k := by
  obtain ⟨card,conn,ht,region⟩ := rooted_shape_facts a
  obtain ⟨child,conn',ht',region'⟩ := remove_root_east a.2 east north ht conn region
  refine rootedFromShape k (shrinkEast a.1.1) ?_ (tree_translate ht' _) (translate_connected conn' _) ?_ ?_
  · rw [shrinkEast, translate37, Finset.card_image_of_injective _ (move_injective _),
      Finset.card_erase_of_mem a.2, card]
    omega
  · exact Finset.mem_image.mpr ⟨(1,0),child,rfl⟩
  · intro p hp
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
    have h := region' q hq
    dsimp [move37]
    omega

private theorem translate_zero (s : Shape37) : translate37 (0,0) s = s := by
  have move : move37 (0,0) = id := by funext p; simp [move37]
  simp [translate37, move]

private theorem east_grow_membership {k : ℕ} (a : RootedNE k) :
    (1,0) ∈ growEast a.1.1 ∧ (0,1) ∉ growEast a.1.1 := by
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(0,0),a.2,rfl⟩),?_⟩
  intro h
  rcases Finset.mem_insert.mp h with e | h
  · simp at e
  · obtain ⟨p,hp,e⟩ := Finset.mem_image.mp h
    have h := (rooted_shape_facts a).2.2.2 p hp
    have hx := congrArg Prod.fst e
    dsimp [move37] at hx
    omega

private theorem grow_shrink {k : ℕ} (a : RootedNE (k+1)) :
    growEast (shrinkEast a.1.1) = a.1.1 := by
  unfold growEast shrinkEast
  rw [translate_translate]
  have eq : move37 (1,0) (-1,0) = (0,0) := by decide
  rw [eq,translate_zero,Finset.insert_erase a.2]

private theorem shrink_grow {k : ℕ} (a : RootedNE k) :
    shrinkEast (growEast a.1.1) = a.1.1 := by
  have h : (0,0) ∉ translate37 (1,0) a.1.1 := by
    intro hr
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp hr
    have bounds := (rooted_shape_facts a).2.2.2 p hp
    have hx := congrArg Prod.fst e
    dsimp [move37] at hx
    omega
  unfold growEast shrinkEast
  rw [Finset.erase_insert h, translate_translate]
  have eq : move37 (-1,0) (1,0) = (0,0) := by decide
  rw [eq,translate_zero]

private def swapShape (s : Shape37) : Shape37 := s.image fun p => (p.2,p.1)

private theorem mem_swap (s : Shape37) (p : Cell37) :
    p ∈ swapShape s ↔ (p.2,p.1) ∈ s := by
  unfold swapShape
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact hq
  · intro hp
    exact ⟨(p.2,p.1),hp,Prod.eta p⟩

private theorem swap_action {k : ℕ} (a : RootedNE k) :
    ((DihedralGroup.sr 1 : DihedralGroup 4) • a.1).1 = swapShape a.1.1 := by
  let s := a.1.1
  have he : symShape (DihedralGroup.sr 1 : DihedralGroup 4) s = swapShape s := by
    unfold symShape swapShape
    congr 1
    funext p
    change (-(-p.2),p.1) = (p.2,p.1)
    simp
  have hroot : (0,0) ∈ swapShape s := (mem_swap _ _).mpr a.2
  change norm37 (symShape (DihedralGroup.sr 1) s) = swapShape s
  rw [he]
  refine normalized_of_zero_bounds ⟨(0,0),hroot,rfl⟩ ⟨(0,0),hroot,rfl⟩ ?_
  intro p hp
  have h := (rooted_shape_facts a).2.2.2 _ ((mem_swap _ _).mp hp)
  exact ⟨h.2,h.1⟩

private noncomputable def swapRooted {k : ℕ} (a : RootedNE k) : RootedNE k :=
  ⟨(DihedralGroup.sr 1 : DihedralGroup 4) • a.1, by
    rw [swap_action]
    exact (mem_swap _ _).mpr a.2⟩

private theorem swap_involutive {k : ℕ} : Function.Involutive (swapRooted (k := k)) := by
  intro a
  apply Subtype.ext
  apply Subtype.ext
  change ((DihedralGroup.sr 1 : DihedralGroup 4) • (swapRooted a).1).1 = a.1.1
  rw [swap_action, show (swapRooted a).1.1 = swapShape a.1.1 from swap_action a]
  ext p
  simp [mem_swap]

private theorem rooted_has_child {k : ℕ} (a : RootedNE (k+1)) :
    (1,0) ∈ a.1.1 ∨ (0,1) ∈ a.1.1 := by
  obtain ⟨hcard,hconn,ht,reg⟩ := rooted_shape_facts a
  have hne : ∃ p ∈ a.1.1, p ≠ (0,0) := by
    by_contra! h
    have hc : a.1.1 ⊆ {(0,0)} := by
      intro p hp
      simpa using h p hp
    have hlt := Finset.card_le_card hc
    rw [hcard,Finset.card_singleton] at hlt
    omega
  obtain ⟨p,hp,hne⟩ := hne
  have hreach := reach_from_southwest_root ht hconn a.2 reg p hp
  rcases hreach.cases_head with (he | ⟨q,hq,_⟩)
  · exact (hne he.symm).elim
  · rcases successor_cases hq.2.2 with he | he
    · exact Or.inl (he ▸ hq.2.1)
    · exact Or.inr (he ▸ hq.2.1)

def rootArms (a b : ℕ) : Shape37 :=
  horizontalSegment 0 a ∪ verticalSegment 0 b

theorem mem_rootArms (a b : ℕ) (p : Cell37) :
    p ∈ rootArms a b ↔
    (p.2 = 0 ∧ 0 ≤ p.1 ∧ p.1 ≤ a) ∨ (p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ b) := by
  simp only [rootArms, Finset.mem_union, mem_horizontal, mem_vertical]

theorem rootArms_card (a b : ℕ) : (rootArms a b).card = a+b+1 := by
  have inter : horizontalSegment 0 a ∩ verticalSegment 0 b = {(0,0)} := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_singleton, mem_horizontal, mem_vertical]
    constructor
    · exact fun h => Prod.ext h.2.1 h.1.1
    · rintro rfl
      exact ⟨⟨rfl,le_rfl,by dsimp; omega⟩,⟨rfl,le_rfl,by dsimp; omega⟩⟩
  have h := Finset.card_union_add_card_inter (horizontalSegment 0 a) (verticalSegment 0 b)
  rw [inter, Finset.card_singleton, horizontal_card _ _ (by omega), vertical_card _ _ (by omega)] at h
  change (rootArms a b).card + 1 = _ at h
  omega

private theorem rootArms_tree (a b : ℕ) : tree37 (rootArms a b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp q hq he hl
    rw [mem_rootArms] at hp hq ⊢
    dsimp
    omega
  · intro p hp q hq he hl
    rw [mem_rootArms] at hp hq ⊢
    dsimp
    omega
  · intro p hp he hn hd
    rw [mem_rootArms] at hp he hn hd
    dsimp at *
    omega

theorem rootArms_root (a b : ℕ) : (0,0) ∈ rootArms a b :=
  (mem_rootArms _ _ _).mpr (Or.inl ⟨rfl,le_rfl,by dsimp; omega⟩)

theorem rootArms_connected (a b : ℕ) : (cellGraph (rootArms a b)).Connected := by
  let s := rootArms a b
  have hc : (0,0) ∈ s := rootArms_root a b
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨(0,0),hc⟩,fun p => ?_⟩
  rcases (mem_rootArms _ _ _).mp p.2 with ⟨h,hl,hr⟩ | ⟨h,hl,hr⟩
  · have path := line_reachable (s := s) (fun t => (t,0)) a
      (fun t h₁ h₂ => (mem_rootArms _ _ _).mpr (Or.inl ⟨rfl,h₁,h₂⟩))
      (fun t => Or.inl ⟨rfl,rfl⟩) (show (0 : ℤ) ≤ 0 from le_rfl) (by omega) hl hr
    convert path using 1
    exact Subtype.ext (Prod.ext rfl h)
  · have path := line_reachable (s := s) (fun t => (0,t)) b
      (fun t h₁ h₂ => (mem_rootArms _ _ _).mpr (Or.inr ⟨rfl,h₁,h₂⟩))
      (fun t => Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) (show (0 : ℤ) ≤ 0 from le_rfl)
      (by omega) hl hr
    convert path using 1
    exact Subtype.ext (Prod.ext h rfl)

private noncomputable def rootedArms (k : ℕ) (i : Fin k) : RootedNE (k+1) :=
  rootedFromShape (k+1) (rootArms (i.val+1) (k-i.val))
    (by have hi := i.isLt; rw [rootArms_card]; omega) (rootArms_tree _ _)
    (rootArms_connected _ _) (rootArms_root _ _) (fun p h => by
      have h' := (mem_rootArms _ _ _).mp h
      omega)

private theorem rootArms_child_membership (k : ℕ) (i : Fin k) :
    (1,0) ∈ (rootedArms k i).1.1 ∧ (0,1) ∈ (rootedArms k i).1.1 := by
  have hi := i.isLt
  exact ⟨(mem_rootArms _ _ _).mpr (Or.inl ⟨rfl,by dsimp; omega,by dsimp; omega⟩),
    (mem_rootArms _ _ _).mpr (Or.inr ⟨rfl,by dsimp; omega,by dsimp; omega⟩)⟩

private theorem root_with_two_children {k : ℕ} (a : RootedNE (k+1))
    (east : (1,0) ∈ a.1.1) (north : (0,1) ∈ a.1.1) :
    ∃ i : Fin k, rootedArms k i = a := by
  let s := a.1.1
  obtain ⟨hcard,hconn,ht,reg⟩ := rooted_shape_facts a
  have hS : s.Nonempty := ⟨(0,0),a.2⟩
  let x := (s.image Prod.fst).max' (hS.image _)
  let y := (s.image Prod.snd).max' (hS.image _)
  have hX (p : Cell37) (hp : p ∈ s) : p.1 ≤ x :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  have hY (p : Cell37) (hp : p ∈ s) : p.2 ≤ y :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  have xPos : 1 ≤ x := hX (1,0) east
  have yPos : 1 ≤ y := hY (0,1) north
  have onAxis (p : Cell37) (hp : p ∈ s) : p.1 = 0 ∨ p.2 = 0 :=
    arms_above_split ht hconn a.2 hp east north (reg p hp).1 (reg p hp).2
  have right : (x,0) ∈ s := by
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp (show x ∈ s.image Prod.fst from Finset.max'_mem _ _)
    have ey := (onAxis p hp).resolve_left (by omega)
    have ep : p = (x,0) := Prod.ext e ey
    exact ep ▸ hp
  have top : (0,y) ∈ s := by
    obtain ⟨p,hp,e⟩ := Finset.mem_image.mp (show y ∈ s.image Prod.snd from Finset.max'_mem _ _)
    have ex := (onAxis p hp).resolve_right (by omega)
    have ep : p = (0,y) := Prod.ext ex e
    exact ep ▸ hp
  have eq : s = rootArms x.toNat y.toNat := by
    ext p
    rw [mem_rootArms, Int.toNat_of_nonneg (by omega : 0 ≤ x), Int.toNat_of_nonneg (by omega : 0 ≤ y)]
    constructor
    · intro hp
      rcases onAxis p hp with ex | ey
      · exact Or.inr ⟨ex,(reg p hp).2,hY p hp⟩
      · exact Or.inl ⟨ey,(reg p hp).1,hX p hp⟩
    · rintro (⟨ey,l,r⟩ | ⟨ex,l,r⟩)
      · have h := row_interval ht a.2 right l r
        simpa only [← ey,Prod.eta] using h
      · have h := col_interval ht a.2 top l r
        simpa only [← ex,Prod.eta] using h
  have size : s.card = k+1+1 := hcard
  rw [eq, rootArms_card] at size
  let i : Fin k := ⟨x.toNat-1,by omega⟩
  refine ⟨i,?_⟩
  apply Subtype.ext
  apply Subtype.ext
  change rootArms (i.val+1) (k-i.val) = s
  rw [eq]
  congr 1 <;> dsimp [i] <;> omega

private abbrev RootedStep (k : ℕ) := RootedNE k ⊕ (RootedNE k ⊕ Fin k)

private noncomputable def rootedDecode (k : ℕ) : RootedStep k → RootedNE (k+1)
  | Sum.inl a => rootedGrowEast k a
  | Sum.inr (Sum.inl a) => swapRooted (rootedGrowEast k a)
  | Sum.inr (Sum.inr i) => rootedArms k i

private theorem north_grow_membership {k : ℕ} (a : RootedNE k) :
    (1,0) ∉ (swapRooted (rootedGrowEast k a)).1.1 ∧
      (0,1) ∈ (swapRooted (rootedGrowEast k a)).1.1 := by
  change (1,0) ∉ ((DihedralGroup.sr 1 : DihedralGroup 4) • (rootedGrowEast k a).1).1 ∧
    (0,1) ∈ ((DihedralGroup.sr 1 : DihedralGroup 4) • (rootedGrowEast k a).1).1
  rw [swap_action, mem_swap, mem_swap]
  exact ⟨(east_grow_membership a).2,(east_grow_membership a).1⟩

private theorem grow_injective (k : ℕ) : Function.Injective (rootedGrowEast k) := by
  intro a b h
  have he := congrArg (fun s : RootedNE (k+1) => shrinkEast s.1.1) h
  change shrinkEast (growEast a.1.1) = shrinkEast (growEast b.1.1) at he
  rw [shrink_grow a, shrink_grow b] at he
  exact Subtype.ext (Subtype.ext he)

private theorem arms_injective (k : ℕ) : Function.Injective (rootedArms k) := by
  intro i j he
  have es := congrArg (fun s : RootedNE (k+1) => s.1.1) he
  change rootArms (i.val+1) (k-i.val) = rootArms (j.val+1) (k-j.val) at es
  have bound (a b : Fin k) (h : rootArms (a.val+1) (k-a.val) = rootArms (b.val+1) (k-b.val)) :
      a.val ≤ b.val := by
    have edge : (↑(a.val+1),0) ∈ rootArms (a.val+1) (k-a.val) :=
      (mem_rootArms _ _ _).mpr (Or.inl ⟨rfl,by dsimp; omega,le_rfl⟩)
    rw [h,mem_rootArms] at edge
    dsimp at edge
    omega
  exact Fin.ext (le_antisymm (bound i j es) (bound j i es.symm))

private theorem rootedDecode_injective (k : ℕ) : Function.Injective (rootedDecode k) := by
  intro x y e
  have hs := congrArg (fun a : RootedNE (k+1) => a.1.1) e
  rcases x with a | a <;> rcases y with b | b
  · exact congrArg Sum.inl (grow_injective k e)
  · rcases b with b | b
    · exact ((north_grow_membership b).1 (hs ▸ (east_grow_membership a).1)).elim
    · change growEast a.1.1 = (rootedArms k b).1.1 at hs
      exact ((east_grow_membership a).2 (hs.symm ▸ (rootArms_child_membership k b).2)).elim
  · rcases a with a | a
    · exact ((north_grow_membership a).1 (hs.symm ▸ (east_grow_membership b).1)).elim
    · change (rootedArms k a).1.1 = growEast b.1.1 at hs
      exact ((east_grow_membership b).2 (hs ▸ (rootArms_child_membership k a).2)).elim
  · rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inr (congrArg Sum.inl (grow_injective k
        ((swap_involutive (k := k+1)).injective e)))
    · exact ((north_grow_membership a).1 (hs.symm ▸ (rootArms_child_membership k b).1)).elim
    · exact ((north_grow_membership b).1 (hs ▸ (rootArms_child_membership k a).1)).elim
    · exact congrArg Sum.inr (congrArg Sum.inr (arms_injective k e))

private theorem rootedDecode_surjective (k : ℕ) : Function.Surjective (rootedDecode k) := by
  intro a
  have oneChild (b : RootedNE (k+1)) (e : (1,0) ∈ b.1.1) (n : (0,1) ∉ b.1.1) :
      rootedGrowEast k (rootedShrinkEast k b e n) = b :=
    Subtype.ext (Subtype.ext (grow_shrink b))
  by_cases e : (1,0) ∈ a.1.1
  · by_cases n : (0,1) ∈ a.1.1
    · obtain ⟨a,ha⟩ := root_with_two_children a e n
      exact ⟨Sum.inr (Sum.inr a), ha⟩
    · exact ⟨Sum.inl (rootedShrinkEast k a e n),oneChild a e n⟩
  · let b := swapRooted a
    have n := (rooted_has_child a).resolve_left e
    have bs : b.1.1 = swapShape a.1.1 := swap_action a
    have eb : (1,0) ∈ b.1.1 := bs.symm ▸ (mem_swap _ _).mpr n
    have nb : (0,1) ∉ b.1.1 := fun hb => e ((mem_swap _ _).mp (bs ▸ hb))
    refine ⟨Sum.inr (Sum.inl (rootedShrinkEast k b eb nb)),?_⟩
    change swapRooted (rootedGrowEast k (rootedShrinkEast k b eb nb)) = a
    rw [oneChild b eb nb]
    exact swap_involutive a

private theorem rooted_card_step (k : ℕ) :
    Nat.card (RootedNE (k+1)) = 2 * Nat.card (RootedNE k) + k := by
  classical
  have he := Nat.card_congr (Equiv.ofBijective (rootedDecode k)
    ⟨rootedDecode_injective k,rootedDecode_surjective k⟩)
  rw [← he, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    ← Nat.card_eq_fintype_card]
  omega

private theorem rooted_zero_card : Nat.card (RootedNE 0) = 1 := by
  have a : RootedNE 0 := rootedFromShape 0 (rootArms 0 0) (rootArms_card _ _)
    (rootArms_tree _ _) (rootArms_connected _ _) (rootArms_root _ _) (fun p hp => by
      have h := (mem_rootArms _ _ _).mp hp
      omega)
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨a, fun b => Subtype.ext (Subtype.ext ?_)⟩
  have k (c : RootedNE 0) : c.1.1 = {(0,0)} := by
    have size := (rooted_shape_facts c).1
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp size
    have hr := c.2
    rw [hp,Finset.mem_singleton] at hr
    exact hp.trans (congrArg (fun p : Cell37 => ({p} : Shape37)) hr.symm)
  rw [k a,k b]

/-- The number of finite convex lattice trees with southwest root and
`k+1` cells is `2^(k+1) - (k+1)`. -/
theorem rooted_ne_count (k : ℕ) : Nat.card (RootedNE k) = 2^(k+1)-(k+1) := by
  have lower (k : ℕ) : k+1 ≤ 2^(k+1) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [pow_succ]
      omega
  induction k with
  | zero => exact rooted_zero_card
  | succ k ih =>
    rw [rooted_card_step, ih, pow_succ]
    have h := lower k
    omega

end PolyominoCount
