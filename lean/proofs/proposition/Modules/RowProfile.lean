import PathGeometry
import Mathlib.Data.Int.Interval

namespace PolyominoCount

open SimpleGraph

def rowCells (s : Shape37) (y : ℤ) : Finset ℤ :=
  (s.filter fun p => p.2 = y).image Prod.fst

theorem mem_rowCells (s : Shape37) (x y : ℤ) :
    x ∈ rowCells s y ↔ (x,y) ∈ s := by
  unfold rowCells
  simp only [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨p,⟨hp,hy⟩,hx⟩
    exact (show p = (x,y) from Prod.ext hx hy) ▸ hp
  · exact fun h => ⟨(x,y),⟨h,rfl⟩,rfl⟩

/-- Connectivity supplies a vertical bridge across each cut between occupied
rows. The row-intersection lemma makes the bridge column unique. -/
theorem column_of_vertical_bridge {s : Shape37} (conn : (cellGraph s).Connected)
    (cut : ℤ) {p q : Cell37} (hp : p ∈ s) (hq : q ∈ s)
    (below : p.2 ≤ cut) (above : cut < q.2) :
    ∃ x, (x,cut) ∈ s ∧ (x,cut+1) ∈ s := by
  let u : ↑(s : Set Cell37) := ⟨p,hp⟩
  let v : ↑(s : Set Cell37) := ⟨q,hq⟩
  let region : Set ↑(s : Set Cell37) := {p | p.1.2 ≤ cut}
  obtain ⟨walk,_⟩ := conn.exists_isPath u v
  obtain ⟨e,_,hlo,hhi⟩ := walk.exists_boundary_dart region
    (show u ∈ region from below) (show v ∉ region from not_le.mpr above)
  change e.fst.1.2 ≤ cut at hlo
  change ¬ e.snd.1.2 ≤ cut at hhi
  have edge : latticeAdj e.fst.1 e.snd.1 := e.adj
  have h : e.fst.1.2 = cut ∧ e.snd.1.2 = cut+1 ∧ e.snd.1.1 = e.fst.1.1 := by
    rcases edge with h | h | h | h <;> omega
  exact ⟨e.fst.1.1,
    (show e.fst.1 = (e.fst.1.1,cut) from Prod.ext rfl h.1) ▸ e.fst.2,
    (show e.snd.1 = (e.fst.1.1,cut+1) from Prod.ext h.2.2 h.2.1) ▸ e.snd.2⟩

theorem row_nonempty_between {s : Shape37} (conn : (cellGraph s).Connected)
    {i j y : ℤ} (hi : (rowCells s i).Nonempty) (hj : (rowCells s j).Nonempty)
    (lo : i ≤ y) (up : y ≤ j) : (rowCells s y).Nonempty := by
  by_cases hy : y = j
  · simpa [hy] using hj
  obtain ⟨p,hp⟩ := hi
  obtain ⟨q,hq⟩ := hj
  obtain ⟨x,hx,_⟩ := column_of_vertical_bridge conn y ((mem_rowCells _ _ _).mp hp)
    ((mem_rowCells _ _ _).mp hq) lo (by omega)
  exact ⟨x,(mem_rowCells _ _ _).mpr hx⟩

theorem adjacent_rows_bridge {s : Shape37} (ht : tree37 s)
    (conn : (cellGraph s).Connected) (y : ℤ)
    (below : (rowCells s y).Nonempty) (above : (rowCells s (y+1)).Nonempty) :
    ∃! x, x ∈ rowCells s y ∧ x ∈ rowCells s (y+1) := by
  obtain ⟨p,hp⟩ := below
  obtain ⟨q,hq⟩ := above
  obtain ⟨x,hx,hx'⟩ := column_of_vertical_bridge conn y ((mem_rowCells _ _ _).mp hp)
    ((mem_rowCells _ _ _).mp hq) (by dsimp; omega) (by dsimp; omega)
  refine ⟨x,⟨(mem_rowCells _ _ _).mpr hx,(mem_rowCells _ _ _).mpr hx'⟩,?_⟩
  rintro a ⟨ha,ha'⟩
  exact row_intersection_unique ht (by omega)
    ((mem_rowCells _ _ _).mp ha) ((mem_rowCells _ _ _).mp ha') hx hx'

theorem rowCells_eq_interval {s : Shape37} (ht : tree37 s) {y : ℤ}
    (hn : (rowCells s y).Nonempty) :
    rowCells s y = Finset.Icc ((rowCells s y).min' hn) ((rowCells s y).max' hn) := by
  ext x
  rw [Finset.mem_Icc]
  constructor
  · intro hx
    exact ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩
  · rintro ⟨lo,hi⟩
    exact (mem_rowCells _ _ _).mpr (row_interval ht
      ((mem_rowCells _ _ _).mp (Finset.min'_mem _ hn))
      ((mem_rowCells _ _ _).mp (Finset.max'_mem _ hn)) lo hi)

theorem rowCells_card {s : Shape37} (ht : tree37 s) {y : ℤ}
    (hn : (rowCells s y).Nonempty) :
    (rowCells s y).card = ((rowCells s y).max' hn+1-(rowCells s y).min' hn).toNat := by
  have h := congrArg Finset.card (rowCells_eq_interval ht hn)
  exact h.trans (Int.card_Icc _ _)

theorem rows_intersect_at_most_once {s : Shape37} (ht : tree37 s) {y z : ℤ}
    (different : y < z) {a b : ℤ}
    (ay : a ∈ rowCells s y) (az : a ∈ rowCells s z)
    (by' : b ∈ rowCells s y) (bz : b ∈ rowCells s z) : a = b :=
  row_intersection_unique ht different ((mem_rowCells _ _ _).mp ay) ((mem_rowCells _ _ _).mp az)
    ((mem_rowCells _ _ _).mp by') ((mem_rowCells _ _ _).mp bz)

/-- Through a stack of singleton rows, every bridge uses the same column. -/
theorem singleton_bridge_stack {s : Shape37} (ht : tree37 s) (conn : (cellGraph s).Connected)
    {y z : ℤ} (lt : y < z) (hY : (rowCells s y).Nonempty) (hZ : (rowCells s z).Nonempty)
    (singleton : ∀ t : ℤ, y < t → t < z → (rowCells s t).card = 1) :
    ∃ x, x ∈ rowCells s y ∧ x ∈ rowCells s z ∧
      ∀ t : ℤ, y < t → t < z → rowCells s t = {x} := by
  have hb : ∀ n : ℕ, ∀ y z : ℤ, z-y = n+1 → (rowCells s y).Nonempty →
      (rowCells s z).Nonempty → (∀ t : ℤ, y < t → t < z → (rowCells s t).card = 1) →
      ∃ x, x ∈ rowCells s y ∧ x ∈ rowCells s z ∧
        ∀ t : ℤ, y < t → t < z → rowCells s t = {x} := by
    intro n
    induction n with
    | zero =>
      intro lo hi he hlo hhi hsingle
      have eq : hi = lo+1 := by omega
      subst hi
      obtain ⟨x,hx,_⟩ := adjacent_rows_bridge ht conn lo hlo hhi
      exact ⟨x,hx.1,hx.2,fun t h₁ h₂ => by omega⟩
    | succ n ih =>
      intro lo hi he hlo hhi hsingle
      have range : lo+1 < hi := by omega
      have hnext := row_nonempty_between conn hlo hhi (show lo ≤ lo+1 by omega) range.le
      obtain ⟨x,hx,_⟩ := adjacent_rows_bridge ht conn lo hlo hnext
      obtain ⟨xx,hh⟩ := Finset.card_eq_one.mp (hsingle (lo+1) (by omega) range)
      have e : xx = x := by
        have he := hx.2
        rw [hh,Finset.mem_singleton] at he
        exact he.symm
      rw [e] at hh
      obtain ⟨a,ha₁,ha₂,ha⟩ := ih (lo+1) hi (by omega) hnext hhi
        (fun t h₁ h₂ => hsingle t (by omega) h₂)
      have eq : a = x := Finset.mem_singleton.mp (hh ▸ ha₁)
      subst a
      refine ⟨x,hx.1,ha₂,fun t h₁ h₂ => ?_⟩
      by_cases h : t = lo+1
      · exact h.symm ▸ hh
      · exact ha t (by omega) h₂
  exact hb (z-y-1).toNat y z (by omega) hY hZ singleton

structure RowInterval where
  left : ℤ
  right : ℤ
  nonempty : left ≤ right

def RowInterval.columns (i : RowInterval) : Finset ℤ := Finset.Icc i.left i.right

def RowInterval.wide (i : RowInterval) : Prop := i.left < i.right

def RowInterval.ascending (a b : RowInterval) : Prop := a.right = b.left

def RowInterval.descending (a b : RowInterval) : Prop := b.right = a.left

private theorem overlap_endpoints {a b : RowInterval} (wa : a.wide) (wb : b.wide)
    (meet : ∃ x, x ∈ a.columns ∧ x ∈ b.columns)
    (atMostOne : ∀ ⦃x y⦄, x ∈ a.columns → x ∈ b.columns → y ∈ a.columns → y ∈ b.columns → x = y) :
    a.ascending b ∨ a.descending b := by
  obtain ⟨x,hx,hy⟩ := meet
  have low : max a.left b.left ≤ min a.right b.right := by
    simp only [RowInterval.columns,Finset.mem_Icc] at hx hy
    omega
  have high : min a.right b.right ≤ max a.left b.left := by
    by_contra! he
    have a₁ : max a.left b.left ∈ a.columns := by
      rw [RowInterval.columns, Finset.mem_Icc]
      omega
    have b₁ : max a.left b.left ∈ b.columns := by
      rw [RowInterval.columns, Finset.mem_Icc]
      omega
    have a₂ : min a.right b.right ∈ a.columns := by
      rw [RowInterval.columns, Finset.mem_Icc]
      omega
    have b₂ : min a.right b.right ∈ b.columns := by
      rw [RowInterval.columns, Finset.mem_Icc]
      omega
    exact (ne_of_lt he) (atMostOne a₁ b₁ a₂ b₂)
  unfold RowInterval.wide at wa wb
  unfold RowInterval.ascending RowInterval.descending
  omega

private theorem overlap_cannot_reverse {a b c : RowInterval} (wa : a.wide) (wc : c.wide)
    (atMostOne : ∀ ⦃x y⦄, x ∈ a.columns → x ∈ c.columns → y ∈ a.columns → y ∈ c.columns → x = y) :
    ¬ (a.ascending b ∧ b.descending c) ∧ ¬ (a.descending b ∧ b.ascending c) := by
  unfold RowInterval.wide at wa wc
  constructor
  · rintro ⟨hab,hbc⟩
    simp only [RowInterval.ascending, RowInterval.descending] at hab hbc
    have h : a.right = c.right := hab.trans hbc.symm
    have ha : a.right-1 ∈ a.columns := by rw [RowInterval.columns,Finset.mem_Icc]; omega
    have hc : a.right-1 ∈ c.columns := by rw [RowInterval.columns,Finset.mem_Icc]; omega
    have hb : a.right ∈ a.columns := by rw [RowInterval.columns,Finset.mem_Icc]; omega
    have hd : a.right ∈ c.columns := by rw [RowInterval.columns,Finset.mem_Icc]; omega
    have he := atMostOne ha hc hb hd
    omega
  · rintro ⟨hab,hbc⟩
    simp only [RowInterval.ascending, RowInterval.descending] at hab hbc
    have h : a.left = c.left := hab.symm.trans hbc
    have ha : a.left+1 ∈ a.columns := by rw [RowInterval.columns,Finset.mem_Icc]; omega
    have hc : a.left+1 ∈ c.columns := by rw [RowInterval.columns,Finset.mem_Icc]; omega
    have hb : a.left ∈ a.columns := by rw [RowInterval.columns,Finset.mem_Icc]; omega
    have hd : a.left ∈ c.columns := by rw [RowInterval.columns,Finset.mem_Icc]; omega
    have he := atMostOne ha hc hb hd
    omega

/-- Consecutive wide rows touch at adjacent endpoints, even if singleton
rows occur in between. -/
theorem consecutive_wide_rows_touch {s : Shape37} {y z : ℤ} {a b : RowInterval}
    (ht : tree37 s) (conn : (cellGraph s).Connected) (lt : y < z)
    (ha : rowCells s y = a.columns) (hb : rowCells s z = b.columns)
    (wa : a.wide) (wb : b.wide)
    (single : ∀ t : ℤ, y < t → t < z → (rowCells s t).card = 1) :
    a.ascending b ∨ a.descending b := by
  have nonempty (i : RowInterval) : i.columns.Nonempty :=
    ⟨i.left,Finset.mem_Icc.mpr ⟨le_rfl,i.nonempty⟩⟩
  obtain ⟨x,hx,hy,_⟩ := singleton_bridge_stack ht conn lt (ha.symm ▸ nonempty a)
    (hb.symm ▸ nonempty b) single
  refine overlap_endpoints wa wb ⟨x,ha ▸ hx,hb ▸ hy⟩ ?_
  intro x y hx hx' hy hy'
  exact rows_intersect_at_most_once ht lt (ha.symm ▸ hx) (hb.symm ▸ hx')
    (ha.symm ▸ hy) (hb.symm ▸ hy')

/-- The orientation of a wide-row core cannot reverse at an interior wide row. -/
theorem three_wide_rows_do_not_reverse {s : Shape37} {y z : ℤ}
    {a b c : RowInterval} (ht : tree37 s) (lt : y < z)
    (ha : rowCells s y = a.columns) (hc : rowCells s z = c.columns)
    (wa : a.wide) (wc : c.wide) :
    ¬ (a.ascending b ∧ b.descending c) ∧ ¬ (a.descending b ∧ b.ascending c) := by
  apply overlap_cannot_reverse wa wc
  intro x y hx hx' hy hy'
  exact rows_intersect_at_most_once ht lt (ha.symm ▸ hx) (hc.symm ▸ hx')
    (ha.symm ▸ hy) (hc.symm ▸ hy')

end PolyominoCount
