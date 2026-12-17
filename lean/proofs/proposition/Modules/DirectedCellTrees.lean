import QuarterTurnGeometry

namespace PolyominoCount

open SimpleGraph

/-- The incoming directions in a rooted northeast lattice tree. -/
def predecessor (u v : Cell37) : Prop :=
  u = (v.1-1,v.2) ∨ u = (v.1,v.2-1)

/-- Every vertex other than the southwest root has a unique incoming edge. -/
theorem rooted_predecessor {s : Shape37} {r p : Cell37}
    (ht : tree37 s) (conn : (cellGraph s).Connected)
    (root : r ∈ s) (region : ∀ v ∈ s, r.1 ≤ v.1 ∧ r.2 ≤ v.2)
    (hp : p ∈ s) (hne : p ≠ r) :
    ∃! q, q ∈ s ∧ predecessor q p := by
  let u : ↑(s : Set Cell37) := ⟨p,hp⟩
  let v : ↑(s : Set Cell37) := ⟨r,root⟩
  obtain ⟨walk,hwalk⟩ := conn.exists_isPath u v
  have hnil : ¬ walk.Nil := Walk.not_nil_of_ne (fun e => hne (congrArg Subtype.val e))
  have hAdj : latticeAdj p walk.snd.1 := walk.adj_snd hnil
  have bounds := support_rectangle ht hwalk.isTrail (walk.getVert_mem_support 1)
  change (_ ∧ walk.snd.1.1 ≤ max p.1 r.1) ∧ (_ ∧ walk.snd.1.2 ≤ max p.2 r.2) at bounds
  have range := region p hp
  have hsnd : predecessor walk.snd.1 p := by
    rcases hAdj with h | h | h | h
    · omega
    · exact Or.inl (Prod.ext h.1 h.2)
    · omega
    · exact Or.inr (Prod.ext h.1 h.2)
  refine ⟨walk.snd.1,⟨walk.snd.2,hsnd⟩,?_⟩
  have noPair (w : (p.1-1,p.2) ∈ s) (b : (p.1,p.2-1) ∈ s) : False := by
    let q : ↑(s : Set Cell37) := ⟨(p.1,p.2-1),b⟩
    have root_le := (region _ w).1
    have hcell : (p.1-1+1,p.2) ∈ s := by
      have e : p.1-1+1 = p.1 := by omega
      simpa only [e,Prod.eta] using hp
    have h := bridge_height_between ht conn v q
      (show v.1.1 ≤ p.1-1 from root_le)
      (show p.1-1 < q.1.1 from by change p.1-1 < p.1; omega) w hcell
    change _ ∧ p.2 ≤ max r.2 (p.2-1) at h
    have hr := (region _ b).2
    dsimp at hr
    omega
  intro q hq
  obtain ⟨qmem,whereQ⟩ := hq
  have wmem : walk.snd.1 ∈ s := walk.snd.2
  rcases whereQ with e | e <;> rcases hsnd with f | f
  · exact e.trans f.symm
  · exact (noPair (e ▸ qmem) (f ▸ wmem)).elim
  · exact (noPair (f ▸ wmem) (e ▸ qmem)).elim
  · exact e.trans f.symm

/-- If a cell has a child in each direction, its northeast descendants lie on
the two straight arms. -/
theorem arms_above_split {s : Shape37} {c p : Cell37}
    (ht : tree37 s) (conn : (cellGraph s).Connected)
    (hc : c ∈ s) (hp : p ∈ s)
    (east : (c.1+1,c.2) ∈ s) (north : (c.1,c.2+1) ∈ s)
    (hx : c.1 ≤ p.1) (hy : c.2 ≤ p.2) :
    p.1 = c.1 ∨ p.2 = c.2 := by
  by_contra! h
  let u : ↑(s : Set Cell37) := ⟨(c.1,c.2+1),north⟩
  let v : ↑(s : Set Cell37) := ⟨p,hp⟩
  have h' := bridge_height_between ht conn u v (show u.1.1 ≤ c.1 from le_rfl)
    (show c.1 < v.1.1 from by change c.1 < p.1; omega) hc east
  change min (c.2+1) p.2 ≤ c.2 ∧ _ at h'
  omega

def directedStep (s : Shape37) (u v : Cell37) : Prop :=
  u ∈ s ∧ v ∈ s ∧ predecessor u v

abbrev directedReach (s : Shape37) := Relation.ReflTransGen (directedStep s)

def splitCell (s : Shape37) (p : Cell37) : Prop :=
  p ∈ s ∧ (p.1+1,p.2) ∈ s ∧ (p.1,p.2+1) ∈ s

theorem successor_cases {p q : Cell37} (h : predecessor p q) :
    q = (p.1+1,p.2) ∨ q = (p.1,p.2+1) := by
  rcases h with he | he
  · have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp at hx hy
    exact Or.inl (Prod.ext (by dsimp; omega) hy.symm)
  · have hx := congrArg Prod.fst he
    have hy := congrArg Prod.snd he
    dsimp at hx hy
    exact Or.inr (Prod.ext hx.symm (by dsimp; omega))

private theorem split_of_distinct_steps {s : Shape37} {u v w : Cell37}
    (hv : directedStep s u v) (hw : directedStep s u w) (h : v ≠ w) : splitCell s u := by
  refine ⟨hv.1, ?_⟩
  rcases successor_cases hv.2.2 with hv' | hv' <;>
    rcases successor_cases hw.2.2 with hw' | hw'
  · exact (h (hv'.trans hw'.symm)).elim
  · exact ⟨hv' ▸ hv.2.1, hw' ▸ hw.2.1⟩
  · exact ⟨hw' ▸ hw.2.1, hv' ▸ hv.2.1⟩
  · exact (h (hv'.trans hw'.symm)).elim

private theorem step_increases {s : Shape37} {p q : Cell37} (h : directedStep s p q) :
    p.1 ≤ q.1 ∧ p.2 ≤ q.2 ∧ q.1+q.2 = p.1+p.2+1 := by
  rcases successor_cases h.2.2 with rfl | rfl <;> dsimp <;> omega

theorem directedReach_coordinates {s : Shape37} {p q : Cell37} (h : directedReach s p q) :
    p.1 ≤ q.1 ∧ p.2 ≤ q.2 := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail _ step ih =>
    have h := step_increases step
    exact ⟨ih.1.trans h.1, ih.2.trans h.2.1⟩

theorem reach_from_southwest_root {s : Shape37} {r : Cell37}
    (ht : tree37 s) (conn : (cellGraph s).Connected)
    (root : r ∈ s) (region : ∀ v ∈ s, r.1 ≤ v.1 ∧ r.2 ≤ v.2)
    (p : Cell37) (hp : p ∈ s) : directedReach s r p := by
  suffices aux : ∀ (n : ℕ) (q : Cell37), q ∈ s →
      (q.1+q.2-r.1-r.2).toNat = n → directedReach s r q by
    exact aux _ p hp rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro q hq hdist
    by_cases eq : q = r
    · subst q
      exact Relation.ReflTransGen.refl
    obtain ⟨v,⟨hv,hprev⟩,_⟩ := rooted_predecessor ht conn root region hq eq
    have hstep : directedStep s v q := ⟨hv,hq,hprev⟩
    have hh := step_increases hstep
    have lower := region v hv
    have small : (v.1+v.2-r.1-r.2).toNat < n := by omega
    exact (ih _ small _ hv rfl).tail hstep

private theorem split_has_no_later_split {s : Shape37} {p q : Cell37}
    (ht : tree37 s) (conn : (cellGraph s).Connected)
    (hp : splitCell s p) (hq : splitCell s q)
    (hx : p.1 ≤ q.1) (hy : p.2 ≤ q.2) : p = q := by
  rcases arms_above_split ht conn hp.1 hq.1 hp.2.1 hp.2.2 hx hy with e | e
  · have bounds : p.1 ≤ (q.1+1,q.2).1 := by dsimp; omega
    rcases arms_above_split ht conn hp.1 hq.2.1 hp.2.1 hp.2.2 bounds hy with h | h
    · dsimp at h
      omega
    · exact Prod.ext e.symm h.symm
  · have bounds : p.2 ≤ (q.1,q.2+1).2 := by dsimp; omega
    rcases arms_above_split ht conn hp.1 hq.2.2 hp.2.1 hp.2.2 hx bounds with h | h
    · exact Prod.ext h.symm e.symm
    · dsimp at h
      omega

/-- A rooted northeast lattice tree has at most one cell with two children. -/
theorem unique_split_from_root {s : Shape37} {r p q : Cell37}
    (ht : tree37 s) (conn : (cellGraph s).Connected)
    (root : r ∈ s) (region : ∀ v ∈ s, r.1 ≤ v.1 ∧ r.2 ≤ v.2)
    (hp : splitCell s p) (hq : splitCell s q) : p = q := by
  have rToP := reach_from_southwest_root ht conn root region p hp.1
  have rToQ := reach_from_southwest_root ht conn root region q hq.1
  suffices aux : ∀ (n : ℕ) (u : Cell37), (p.1+p.2-u.1-u.2).toNat = n →
      directedReach s u p → directedReach s u q → p = q by
    exact aux _ r rfl rToP rToQ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hd up uq
    rcases up.cases_head with e | ⟨v,hv,vp⟩
    · subst u
      exact split_has_no_later_split ht conn hp hq
        (directedReach_coordinates uq).1 (directedReach_coordinates uq).2
    rcases uq.cases_head with e | ⟨w,hw,wq⟩
    · subst u
      exact (split_has_no_later_split ht conn hq hp
        (directedReach_coordinates up).1 (directedReach_coordinates up).2).symm
    by_cases e : v = w
    · subst w
      have inc := (step_increases hv).2.2
      have bounds := directedReach_coordinates vp
      exact ih _ (by omega) _ rfl vp wq
    · have split : splitCell s u := split_of_distinct_steps hv hw e
      have bounds := directedReach_coordinates up
      have eu := split_has_no_later_split ht conn split hp bounds.1 bounds.2
      have hstep := step_increases hv
      have hvp := directedReach_coordinates vp
      rw [eu] at hstep
      omega

private theorem shared_trunk {s : Shape37} {r p q : Cell37}
    (rp : directedReach s r p) (rq : directedReach s r q) :
    directedReach s p q ∨ directedReach s q p ∨
      ∃ c, splitCell s c ∧ directedReach s r c ∧ directedReach s c p ∧ directedReach s c q := by
  suffices aux : ∀ (n : ℕ) (u : Cell37), (p.1+p.2-u.1-u.2).toNat = n →
      directedReach s u p → directedReach s u q →
      directedReach s p q ∨ directedReach s q p ∨
        ∃ c, splitCell s c ∧ directedReach s u c ∧ directedReach s c p ∧ directedReach s c q by
    exact aux _ r rfl rp rq
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hd up uq
    rcases up.cases_head with e | ⟨v,hv,vp⟩
    · subst u
      exact Or.inl uq
    rcases uq.cases_head with e | ⟨w,hw,wq⟩
    · subst u
      exact Or.inr (Or.inl up)
    by_cases e : v = w
    · subst w
      have inc := (step_increases hv).2.2
      have bounds := directedReach_coordinates vp
      rcases ih _ (by omega) _ rfl vp wq with h | h | ⟨c,hsplit,reach,hcp,hcq⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨c,hsplit,reach.head hv,hcp,hcq⟩)
    · exact Or.inr (Or.inr
        ⟨u,split_of_distinct_steps hv hw e,Relation.ReflTransGen.refl,up,uq⟩)

theorem no_split_is_chain {s : Shape37} {r p q : Cell37}
    (ht : tree37 s) (conn : (cellGraph s).Connected)
    (root : r ∈ s) (region : ∀ v ∈ s, r.1 ≤ v.1 ∧ r.2 ≤ v.2)
    (none : ∀ c, ¬ splitCell s c) (hp : p ∈ s) (hq : q ∈ s) :
    directedReach s p q ∨ directedReach s q p := by
  have rp := reach_from_southwest_root ht conn root region p hp
  have rq := reach_from_southwest_root ht conn root region q hq
  rcases shared_trunk rp rq with h | h | ⟨c,hc,_⟩
  · exact Or.inl h
  · exact Or.inr h
  · exact (none c hc).elim

/-- A rooted northeast lattice tree with a split consists of its directed
trunk and the two straight arms beginning at the split. -/
theorem split_trunk_or_arms {s : Shape37} {r c p : Cell37}
    (ht : tree37 s) (conn : (cellGraph s).Connected)
    (root : r ∈ s) (region : ∀ v ∈ s, r.1 ≤ v.1 ∧ r.2 ≤ v.2)
    (split : splitCell s c) (hp : p ∈ s) :
    directedReach s p c ∨
      (c.1 ≤ p.1 ∧ p.2 = c.2) ∨
      (p.1 = c.1 ∧ c.2 ≤ p.2) := by
  have rp := reach_from_southwest_root ht conn root region p hp
  have rc := reach_from_southwest_root ht conn root region c split.1
  have fromSplit (h : directedReach s c p) :
      (c.1 ≤ p.1 ∧ p.2 = c.2) ∨ (p.1 = c.1 ∧ c.2 ≤ p.2) := by
    obtain ⟨hx,hy⟩ := directedReach_coordinates h
    rcases arms_above_split ht conn split.1 hp split.2.1 split.2.2 hx hy with e | e
    · exact Or.inr ⟨e,hy⟩
    · exact Or.inl ⟨hx,e⟩
  rcases shared_trunk rp rc with h | h | ⟨d,hsplit,_,hdp,_⟩
  · exact Or.inl h
  · exact Or.inr (fromSplit h)
  · have he := unique_split_from_root ht conn root region hsplit split
    exact Or.inr (fromSplit (he ▸ hdp))

end PolyominoCount
