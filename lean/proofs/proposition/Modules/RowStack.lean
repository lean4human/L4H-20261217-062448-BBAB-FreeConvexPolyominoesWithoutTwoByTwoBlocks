import RowProfile
import AxisReflectionCount

namespace PolyominoCount

open SimpleGraph

def rowStack {h : ℕ} (rows : Fin h → RowInterval) : Shape37 :=
  Finset.univ.biUnion fun i => (rows i).columns.image fun x => (x,(i.val : ℤ))

theorem mem_rowStack {h : ℕ} (rows : Fin h → RowInterval) (p : Cell37) :
    p ∈ rowStack rows ↔ ∃ i : Fin h, p.2 = i.val ∧ p.1 ∈ (rows i).columns := by
  simp only [rowStack,Finset.mem_biUnion,Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨i,x,hx,rfl⟩
    exact ⟨i,rfl,hx⟩
  · rintro ⟨i,hy,hx⟩
    exact ⟨i,p.1,hx,Prod.ext rfl hy.symm⟩

theorem rowStack_row {h : ℕ} (rows : Fin h → RowInterval) (i : Fin h) :
    rowCells (rowStack rows) i.val = (rows i).columns := by
  ext x
  rw [mem_rowCells,mem_rowStack]
  constructor
  · rintro ⟨j,e,hx⟩
    change (i.val : ℤ) = j.val at e
    have same : i = j := Fin.ext (by exact_mod_cast e)
    rwa [same]
  · exact fun hx => ⟨i,rfl,hx⟩

theorem rowStack_card {h : ℕ} (rows : Fin h → RowInterval) :
    (rowStack rows).card = ∑ i, (rows i).columns.card := by
  unfold rowStack
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro i hi
    exact Finset.card_image_of_injective _ fun x y e => congrArg Prod.fst e
  · intro i hi j hj neq
    apply Finset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨v,_,e⟩ := Finset.mem_image.mp hq
    have eq := congrArg Prod.snd e
    change (j.val : ℤ) = i.val at eq
    exact neq (Fin.ext (by exact_mod_cast eq.symm))

private theorem adjacent_rows_meet_in_stack {h : ℕ} (rows : Fin h → RowInterval)
    (bridge : ∀ i j : Fin h, j.val = i.val+1 →
      ∃ x, x ∈ (rows i).columns ∧ x ∈ (rows j).columns) :
    ∀ i j : Fin h, j.val = i.val+1 →
      ∃ x, (x,(i.val : ℤ)) ∈ rowStack rows ∧ (x,(j.val : ℤ)) ∈ rowStack rows := by
  intro i j next
  obtain ⟨x,hx,hy⟩ := bridge i j next
  exact ⟨x,(mem_rowStack _ _).mpr ⟨i,rfl,hx⟩,(mem_rowStack _ _).mpr ⟨j,rfl,hy⟩⟩

/-- Intervals of row columns give a convex lattice tree when occupied rows for
each column are intervals and each pair of adjacent rows shares at most one column. -/
theorem rowStack_tree {h : ℕ} (rows : Fin h → RowInterval)
    (column : ∀ i j t : Fin h, i ≤ t → t ≤ j → ∀ x,
      x ∈ (rows i).columns → x ∈ (rows j).columns → x ∈ (rows t).columns)
    (one : ∀ i j : Fin h, j.val = i.val+1 → ∀ a b,
      a ∈ (rows i).columns → a ∈ (rows j).columns →
      b ∈ (rows i).columns → b ∈ (rows j).columns → a = b) :
    tree37 (rowStack rows) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp q hq first lower
    obtain ⟨i,ip,ipx⟩ := (mem_rowStack rows p).mp hp
    obtain ⟨j,jq,jqx⟩ := (mem_rowStack rows q).mp hq
    have binds : i.val+1 ≤ j.val := by omega
    let t : Fin h := ⟨i.val+1,lt_of_le_of_lt binds j.isLt⟩
    refine (mem_rowStack _ _).mpr ⟨t,by dsimp [t]; omega,?_⟩
    exact column i j t (show i.val ≤ t.val by dsimp [t]; omega)
      (show t.val ≤ j.val from binds) _ ipx (first ▸ jqx)
  · intro p hp q hq same lower
    obtain ⟨i,ip,ipx⟩ := (mem_rowStack rows p).mp hp
    obtain ⟨j,jq,jqx⟩ := (mem_rowStack rows q).mp hq
    have e : j = i := Fin.ext (by omega)
    subst j
    refine (mem_rowStack _ _).mpr ⟨i,ip,?_⟩
    rw [RowInterval.columns,Finset.mem_Icc] at ipx jqx ⊢
    dsimp
    omega
  · intro p hp e n en
    obtain ⟨i,ip,ipx⟩ := (mem_rowStack rows p).mp hp
    obtain ⟨j,jp,jpx⟩ := (mem_rowStack rows (p.1+1,p.2)).mp e
    obtain ⟨r,rp,rpx⟩ := (mem_rowStack rows (p.1,p.2+1)).mp n
    obtain ⟨t,tp,tpx⟩ := (mem_rowStack rows (p.1+1,p.2+1)).mp en
    dsimp at jp rp tp jpx rpx tpx
    have eq : j = i := Fin.ext (by omega)
    have eq' : t = r := Fin.ext (by omega)
    subst j
    subst t
    have h := one i r (by omega) p.1 (p.1+1) ipx rpx jpx tpx
    omega

private theorem row_path {h : ℕ} (rows : Fin h → RowInterval) (i : Fin h) {a b : ℤ}
    (ha : a ∈ (rows i).columns) (hb : b ∈ (rows i).columns) :
    let s := rowStack rows
    let u : ↑(s : Set Cell37) := ⟨(a,i.val), (mem_rowStack _ _).mpr ⟨i,rfl,ha⟩⟩
    let v : ↑(s : Set Cell37) := ⟨(b,i.val), (mem_rowStack _ _).mpr ⟨i,rfl,hb⟩⟩
    (cellGraph s).Reachable u v := by
  let s := rowStack rows
  let r := rows i
  have aBounds := Finset.mem_Icc.mp ha
  have bBounds := Finset.mem_Icc.mp hb
  have reach := line_reachable (s := s) (fun t => (r.left+t,(i.val : ℤ))) (r.right-r.left)
    (fun t lo up => (mem_rowStack _ _).mpr ⟨i,rfl,Finset.mem_Icc.mpr
      ⟨by dsimp [r] at *; omega,by dsimp [r] at *; omega⟩⟩)
    (fun t => Or.inl ⟨by dsimp; omega,rfl⟩)
    (x := a-r.left) (y := b-r.left)
    (by dsimp [r]; omega) (by dsimp [r]; omega)
    (by dsimp [r]; omega) (by dsimp [r]; omega)
  dsimp only
  convert reach using 1 <;> apply Subtype.ext <;> ext <;> dsimp <;> omega

theorem rowStack_connected {h : ℕ} (rows : Fin h → RowInterval) (nonzero : 0 < h)
    (bridge : ∀ i j : Fin h, j.val = i.val+1 →
      ∃ x, x ∈ (rows i).columns ∧ x ∈ (rows j).columns) :
    (cellGraph (rowStack rows)).Connected := by
  let s := rowStack rows
  let point (i : Fin h) (x : ℤ) (hx : x ∈ (rows i).columns) : ↑(s : Set Cell37) :=
    ⟨(x,i.val), (mem_rowStack _ _).mpr ⟨i,rfl,hx⟩⟩
  have hleft (i : Fin h) : (rows i).left ∈ (rows i).columns :=
    Finset.mem_Icc.mpr ⟨le_rfl,(rows i).nonempty⟩
  let rep (i : Fin h) := point i (rows i).left (hleft i)
  let first : Fin h := ⟨0,nonzero⟩
  have climb (n : ℕ) (hn : n < h) : (cellGraph s).Reachable (rep first) (rep ⟨n,hn⟩) := by
    induction n with
    | zero => exact Reachable.rfl
    | succ n ih =>
      let i : Fin h := ⟨n,by omega⟩
      let j : Fin h := ⟨n+1,hn⟩
      obtain ⟨x,hx,hy⟩ := bridge i j rfl
      have ep : (cellGraph s).Adj (point i x hx) (point j x hy) := by
        change latticeAdj (x,(i.val : ℤ)) (x,(j.val : ℤ))
        exact Or.inr (Or.inr (Or.inl ⟨rfl,by dsimp [i,j]⟩))
      exact (ih (by omega)).trans ((row_path rows i (hleft i) hx).trans
        (ep.reachable.trans (row_path rows j hy (hleft j))))
  refine (connected_iff_exists_forall_reachable _).mpr ⟨rep first,fun p => ?_⟩
  obtain ⟨i,hi,hx⟩ := (mem_rowStack _ _).mp p.2
  have h := (climb i.val i.isLt).trans (row_path rows i (hleft i) hx)
  have e : point i p.1.1 hx = p := Subtype.ext (Prod.ext rfl hi.symm)
  change (cellGraph s).Reachable (rep first) (point i p.1.1 hx) at h
  rwa [e] at h

theorem interval_card (a : RowInterval) :
    a.columns.card = (a.right+1-a.left).toNat :=
  Int.card_Icc _ _

theorem narrow_interval_card (a : RowInterval) (h : ¬ a.wide) : a.columns.card = 1 := by
  have he : a.right = a.left := le_antisymm (not_lt.mp h) a.nonempty
  rw [interval_card,he]
  omega

theorem row_stack_representation {s : Shape37} (hn : s.Nonempty) (norm : norm37 s = s)
    (ht : tree37 s) (conn : (cellGraph s).Connected) :
    ∃ (h : ℕ) (rows : Fin h → RowInterval), 0 < h ∧
      rowStack rows = s ∧
      (∀ i, 0 ≤ (rows i).left) ∧ ∃ i, (rows i).left = 0 := by
  obtain ⟨minX,minY,region⟩ := normalized_coordinate_bounds hn norm
  let upper := (s.image Prod.snd).max' (hn.image _)
  have bound (p : Cell37) (hp : p ∈ s) : p.2 ≤ upper :=
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ hp)
  obtain ⟨p,hp,he⟩ := Finset.mem_image.mp (show upper ∈ s.image Prod.snd from Finset.max'_mem _ _)
  have hUpper : 0 ≤ upper := by have h := (region p hp).2; omega
  let h := upper.toNat+1
  have nonempty (i : Fin h) : (rowCells s i.val).Nonempty := by
    have hin : (i.val : ℤ) ≤ upper := by have t := i.isLt; dsimp [h] at t; omega
    obtain ⟨q,hq,e⟩ := minY
    have hq' : (q.1,0) ∈ s := (show q = (q.1,0) from Prod.ext rfl e) ▸ hq
    have hp' : (p.1,upper) ∈ s := (show p = (p.1,upper) from Prod.ext rfl he) ▸ hp
    exact row_nonempty_between conn ⟨q.1,(mem_rowCells _ _ _).mpr hq'⟩
      ⟨p.1,(mem_rowCells _ _ _).mpr hp'⟩ (by omega) hin
  let profile (i : Fin h) : RowInterval :=
    ⟨(rowCells s i.val).min' (nonempty i), (rowCells s i.val).max' (nonempty i),
      Finset.min'_le _ _ (Finset.max'_mem _ _)⟩
  have columns (i : Fin h) : rowCells s i.val = (profile i).columns := rowCells_eq_interval ht (nonempty i)
  have eq : rowStack profile = s := by
    ext q
    rw [mem_rowStack]
    constructor
    · rintro ⟨i,hy,hx⟩
      rw [← columns i,mem_rowCells] at hx
      exact (show (q.1,(i.val : ℤ)) = q from Prod.ext rfl hy.symm) ▸ hx
    · intro hq
      have lo := (region q hq).2
      have hi := bound q hq
      let i : Fin h := ⟨q.2.toNat,by dsimp [h]; omega⟩
      have e : q.2 = i.val := by dsimp [i]; omega
      refine ⟨i,e,?_⟩
      rw [← columns i,mem_rowCells,← e]
      exact hq
  refine ⟨h,profile,by dsimp [h]; omega,eq,?_,?_⟩
  · intro i
    let x := (profile i).left
    have hx : x ∈ (profile i).columns := Finset.mem_Icc.mpr ⟨le_rfl,(profile i).nonempty⟩
    have inS : (x,(i.val : ℤ)) ∈ s := (mem_rowCells _ _ _).mp ((columns i).symm ▸ hx)
    exact (region _ inS).1
  · obtain ⟨q,hq,hx⟩ := minX
    have inStack : q ∈ rowStack profile := eq.symm ▸ hq
    obtain ⟨i,_,hi⟩ := (mem_rowStack _ _).mp inStack
    have hlo := (Finset.mem_Icc.mp hi).1
    have member : ((profile i).left,(i.val : ℤ)) ∈ s :=
      (mem_rowCells _ _ _).mp ((columns i).symm ▸
        (show (profile i).left ∈ (profile i).columns from
          Finset.mem_Icc.mpr ⟨le_rfl,(profile i).nonempty⟩))
    exact ⟨i,by have h := (region _ member).1; dsimp at h; omega⟩

/-- Two wide rows separated by singleton rows in an eligible stack. -/
def ConsecutiveWide {h : ℕ} (rows : Fin h → RowInterval) (i j : Fin h) : Prop :=
  i < j ∧ (rows i).wide ∧ (rows j).wide ∧ ∀ t : Fin h, i < t → t < j → ¬ (rows t).wide

theorem stack_wide_pair_direction {h : ℕ} {rows : Fin h → RowInterval}
    (ht : tree37 (rowStack rows)) (conn : (cellGraph (rowStack rows)).Connected)
    {i j : Fin h} (pair : ConsecutiveWide rows i j) :
    (rows i).ascending (rows j) ∨ (rows i).descending (rows j) := by
  have hlt : (i.val : ℤ) < j.val := by exact_mod_cast pair.1
  refine consecutive_wide_rows_touch ht conn hlt (rowStack_row rows i) (rowStack_row rows j)
    pair.2.1 pair.2.2.1 ?_
  intro t lo hi
  have t0 : 0 ≤ t := by omega
  let v : Fin h := ⟨t.toNat,by have hj := j.isLt; omega⟩
  have eq : (v.val : ℤ) = t := by dsimp [v]; omega
  rw [← eq,rowStack_row]
  have vlo : i < v := by
    change i.val < v.val
    omega
  have vhi : v < j := by
    change v.val < j.val
    omega
  exact narrow_interval_card _ (pair.2.2.2 v vlo vhi)

theorem stack_pair_same_direction {h : ℕ} {rows : Fin h → RowInterval}
    (ht : tree37 (rowStack rows)) (conn : (cellGraph (rowStack rows)).Connected)
    {i j t : Fin h} (left : ConsecutiveWide rows i j) (right : ConsecutiveWide rows j t) :
    (rows i).ascending (rows j) ↔ (rows j).ascending (rows t) := by
  have no := three_wide_rows_do_not_reverse (b := rows j) ht
    (show (i.val : ℤ) < t.val from by exact_mod_cast left.1.trans right.1)
    (rowStack_row rows i) (rowStack_row rows t) left.2.1 right.2.2.1
  constructor
  · intro up
    rcases stack_wide_pair_direction ht conn right with h | h
    · exact h
    · exact (no.1 ⟨up,h⟩).elim
  · intro up
    rcases stack_wide_pair_direction ht conn left with h | h
    · exact h
    · exact (no.2 ⟨h,up⟩).elim

private theorem previous_wide {h : ℕ} (rows : Fin h → RowInterval) (i : Fin h)
    (wide : (rows i).wide) (before : ∃ a : Fin h, a < i ∧ (rows a).wide) :
    ∃ j, ConsecutiveWide rows j i := by
  classical
  let earlier : Finset (Fin h) := Finset.univ.filter fun t => t < i ∧ (rows t).wide
  have hn : earlier.Nonempty := by
    obtain ⟨a,h₁,h₂⟩ := before
    exact ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₁,h₂⟩⟩
  let j := earlier.max' hn
  have fit := (Finset.mem_filter.mp (Finset.max'_mem earlier hn)).2
  refine ⟨j,fit.1,fit.2,wide,fun t ht hti hw => ?_⟩
  have he : t ∈ earlier := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hti,hw⟩
  exact (not_lt_of_ge (Finset.le_max' _ _ he)) ht

private theorem wide_successor_unique {h : ℕ} {rows : Fin h → RowInterval}
    {i j t : Fin h} (ij : ConsecutiveWide rows i j) (it : ConsecutiveWide rows i t) :
    j = t := by
  rcases lt_trichotomy j t with h | h | h
  · exact (it.2.2.2 j ij.1 h ij.2.2.1).elim
  · exact h
  · exact (ij.2.2.2 t it.1 h it.2.2.1).elim

/-- Every consecutive pair in a wide-row core has the orientation of its
first pair. -/
theorem wide_orientation_constant {h : ℕ} {rows : Fin h → RowInterval}
    (ht : tree37 (rowStack rows)) (conn : (cellGraph (rowStack rows)).Connected)
    {first second : Fin h} (leading : ConsecutiveWide rows first second)
    (least : ∀ t, (rows t).wide → first ≤ t) {i j : Fin h}
    (pair : ConsecutiveWide rows i j) :
    (rows i).ascending (rows j) ↔ (rows first).ascending (rows second) := by
  suffices aux : ∀ n : ℕ, ∀ a b : Fin h, a.val = n → ConsecutiveWide rows a b →
      ((rows a).ascending (rows b) ↔ (rows first).ascending (rows second)) by
    exact aux _ _ _ rfl pair
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b he ab
    by_cases equiv : a = first
    · subst a
      have hb := wide_successor_unique ab leading
      rw [hb]
    · have hFirst : first < a := lt_of_le_of_ne (least a ab.2.1) (Ne.symm equiv)
      obtain ⟨prev,step⟩ := previous_wide rows a ab.2.1 ⟨first,hFirst,leading.2.1⟩
      have earlier : prev.val < n := by rw [← he]; exact step.1
      exact (stack_pair_same_direction ht conn step ab).symm.trans
        (ih _ earlier prev a rfl step)

private theorem wide_brackets {h : ℕ} (rows : Fin h → RowInterval)
    {first last i j : Fin h} (hf : (rows first).wide) (hl : (rows last).wide)
    (lo : first ≤ i) (hi : j ≤ last) (step : j.val = i.val+1) :
    ∃ a b, ConsecutiveWide rows a b ∧ a ≤ i ∧ j ≤ b := by
  classical
  let lower : Finset (Fin h) := Finset.univ.filter fun t => t ≤ i ∧ (rows t).wide
  let upper : Finset (Fin h) := Finset.univ.filter fun t => j ≤ t ∧ (rows t).wide
  have hLower : lower.Nonempty := ⟨first,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo,hf⟩⟩
  have hUpper : upper.Nonempty := ⟨last,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hl⟩⟩
  let a := lower.max' hLower
  let b := upper.min' hUpper
  have ha := (Finset.mem_filter.mp (Finset.max'_mem lower hLower)).2
  have hb := (Finset.mem_filter.mp (Finset.min'_mem upper hUpper)).2
  have hij : i < j := by change i.val < j.val; omega
  refine ⟨a,b,⟨ha.1.trans_lt (hij.trans_le hb.1),ha.2,hb.2,?_⟩,ha.1,hb.1⟩
  intro t h₁ h₂ hw
  by_cases ht : t ≤ i
  · have mem : t ∈ lower := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,hw⟩
    exact (not_le_of_gt h₁) (Finset.le_max' _ _ mem)
  · have tj : j ≤ t := by change j.val ≤ t.val; change ¬ t.val ≤ i.val at ht; omega
    have mem : t ∈ upper := Finset.mem_filter.mpr ⟨Finset.mem_univ _,tj,hw⟩
    exact (not_le_of_gt h₂) (Finset.min'_le _ _ mem)

private theorem singleton_interval_endpoints (a : RowInterval) {x : ℤ}
    (he : a.columns = {x}) : a.left = x ∧ a.right = x := by
  have h₁ : a.left ∈ a.columns := Finset.mem_Icc.mpr ⟨le_rfl,a.nonempty⟩
  have h₂ : a.right ∈ a.columns := Finset.mem_Icc.mpr ⟨a.nonempty,le_rfl⟩
  rw [he,Finset.mem_singleton] at h₁ h₂
  exact ⟨h₁,h₂⟩

/-- The common orientation of consecutive wide rows supplies the matching
endpoints at every pair of adjacent rows in the core. -/
theorem core_rows_ascending {h : ℕ} {rows : Fin h → RowInterval}
    (ht : tree37 (rowStack rows)) (conn : (cellGraph (rowStack rows)).Connected)
    {first last i j : Fin h} (hf : (rows first).wide) (hl : (rows last).wide)
    (lo : first ≤ i) (hi : j ≤ last) (step : j.val = i.val+1)
    (orient : ∀ a b, ConsecutiveWide rows a b → (rows a).ascending (rows b)) :
    (rows i).ascending (rows j) := by
  obtain ⟨a,b,pair,hai,hjb⟩ := wide_brackets rows hf hl lo hi step
  have angle := orient a b pair
  have bounds : (a.val : ℤ) < b.val := by exact_mod_cast pair.1
  have inside (t : ℤ) (h₁ : (a.val : ℤ) < t) (h₂ : t < b.val) :
      (rowCells (rowStack rows) t).card = 1 := by
    let v : Fin h := ⟨t.toNat,by have hb := b.isLt; omega⟩
    have he : (v.val : ℤ) = t := by dsimp [v]; omega
    rw [← he,rowStack_row]
    apply narrow_interval_card
    exact pair.2.2.2 v (show a.val < v.val by omega) (show v.val < b.val by omega)
  have occupied (u : Fin h) : (rowCells (rowStack rows) u.val).Nonempty := by
    rw [rowStack_row]
    exact ⟨(rows u).left,Finset.mem_Icc.mpr ⟨le_rfl,(rows u).nonempty⟩⟩
  obtain ⟨x,hx,hy,hs⟩ := singleton_bridge_stack ht conn bounds (occupied a) (occupied b) inside
  rw [rowStack_row] at hx hy
  have xA := (Finset.mem_Icc.mp hx).2
  have xB := (Finset.mem_Icc.mp hy).1
  have xe : x = (rows a).right := by change (rows a).right = (rows b).left at angle; omega
  have ht₁ : (rows i).right = x := by
    by_cases he : i = a
    · rw [he,xe]
    · have hl : a < i := lt_of_le_of_ne hai (Ne.symm he)
      have hj : i < b := by
        apply lt_of_lt_of_le _ hjb
        change i.val < j.val
        omega
      have H := hs i.val (by exact_mod_cast hl) (by exact_mod_cast hj)
      rw [rowStack_row] at H
      exact (singleton_interval_endpoints _ H).2
  have ht₂ : (rows j).left = x := by
    by_cases he : j = b
    · rw [he,xe]
      exact angle.symm
    · have hl : a < j := by
        apply lt_of_le_of_lt hai
        change i.val < j.val
        omega
      have hu : j < b := lt_of_le_of_ne hjb he
      have H := hs j.val (by exact_mod_cast hl) (by exact_mod_cast hu)
      rw [rowStack_row] at H
      exact (singleton_interval_endpoints _ H).1
  exact ht₁.trans ht₂.symm

end PolyominoCount
