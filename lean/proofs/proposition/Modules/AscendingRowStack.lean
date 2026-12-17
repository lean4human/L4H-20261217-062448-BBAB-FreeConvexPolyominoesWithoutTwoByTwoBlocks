import RowStack

namespace PolyominoCount

open SimpleGraph

/-- A core with ascending endpoints, with an optional stack of singleton rows
at each end. The columns of the singleton stacks lie in their adjacent core rows. -/
structure AscendingRowStack {h : ℕ} (rows : Fin h → RowInterval)
    (first last : Fin h) where
  nonemptyCore : first ≤ last
  bottom : ℤ
  top : ℤ
  bottomIn : bottom ∈ (rows first).columns
  topIn : top ∈ (rows last).columns
  below : ∀ i < first, (rows i).columns = {bottom}
  above : ∀ i, last < i → (rows i).columns = {top}
  adjacent : ∀ i j : Fin h, first ≤ i → j ≤ last → j.val = i.val+1 →
    (rows i).ascending (rows j)

private theorem coreBounds {h : ℕ} {rows : Fin h → RowInterval}
    {first last i j : Fin h} (shape : AscendingRowStack rows first last)
    (lo : first ≤ i) (mid : i ≤ j) (hi : j ≤ last) :
    (rows i).left ≤ (rows j).left ∧ (rows i).right ≤ (rows j).right := by
  suffices aux : ∀ n : ℕ, ∀ a b : Fin h, b.val-a.val = n →
      first ≤ a → a ≤ b → b ≤ last →
        (rows a).left ≤ (rows b).left ∧ (rows a).right ≤ (rows b).right by
    exact aux _ _ _ rfl lo mid hi
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b he alo hab bhi
    by_cases same : a = b
    · subst b
      exact ⟨le_rfl,le_rfl⟩
    · have ab : a.val < b.val := lt_of_le_of_ne hab (fun h => same (Fin.ext h))
      let j : Fin h := ⟨b.val-1,by have hb := b.isLt; omega⟩
      have aj : a ≤ j := by change a.val ≤ j.val; dsimp [j]; omega
      have jb : j ≤ b := by change j.val ≤ b.val; dsimp [j]; omega
      have step : b.val = j.val+1 := by dsimp [j]; omega
      have earlier := ih (j.val-a.val) (by dsimp [j]; omega) a j rfl alo aj (jb.trans bhi)
      have eq : (rows j).right = (rows b).left := shape.adjacent j b (alo.trans aj) bhi step
      exact ⟨earlier.1.trans ((rows j).nonempty.trans (le_of_eq eq)),
        earlier.2.trans ((le_of_eq eq).trans (rows b).nonempty)⟩

theorem AscendingRowStack.tree {h : ℕ} {rows : Fin h → RowInterval}
    {first last : Fin h} (shape : AscendingRowStack rows first last) :
    tree37 (rowStack rows) := by
  apply rowStack_tree
  · intro i j t hit htj x xi xj
    by_cases tb : t < first
    · have ib := lt_of_le_of_lt hit tb
      rw [shape.below _ ib, Finset.mem_singleton] at xi
      rw [shape.below _ tb,Finset.mem_singleton]
      exact xi
    by_cases ta : last < t
    · have ja := lt_of_lt_of_le ta htj
      rw [shape.above _ ja, Finset.mem_singleton] at xj
      rw [shape.above _ ta,Finset.mem_singleton]
      exact xj
    have tFirst : first ≤ t := le_of_not_gt tb
    have tLast : t ≤ last := le_of_not_gt ta
    have leftCoverage : (rows t).left ≤ x := by
      by_cases h : last < j
      · rw [shape.above _ h,Finset.mem_singleton] at xj
        have hTop := (Finset.mem_Icc.mp shape.topIn).1
        exact (coreBounds shape tFirst tLast le_rfl).1.trans (xj ▸ hTop)
      · have bnd := (Finset.mem_Icc.mp xj).1
        exact (coreBounds shape tFirst htj (le_of_not_gt h)).1.trans bnd
    have rightCoverage : x ≤ (rows t).right := by
      by_cases h : i < first
      · rw [shape.below _ h,Finset.mem_singleton] at xi
        have hBottom := (Finset.mem_Icc.mp shape.bottomIn).2
        exact (xi ▸ hBottom).trans (coreBounds shape le_rfl tFirst tLast).2
      · have bnd := (Finset.mem_Icc.mp xi).2
        exact bnd.trans (coreBounds shape (le_of_not_gt h) hit tLast).2
    exact Finset.mem_Icc.mpr ⟨leftCoverage,rightCoverage⟩
  · intro i j step a b ha ha' hb hb'
    by_cases h : i < first
    · rw [shape.below _ h,Finset.mem_singleton] at ha hb
      exact ha.trans hb.symm
    by_cases h' : last < j
    · rw [shape.above _ h',Finset.mem_singleton] at ha' hb'
      exact ha'.trans hb'.symm
    have e : (rows i).right = (rows j).left :=
      shape.adjacent i j (le_of_not_gt h) (le_of_not_gt h') step
    have ha₁ := (Finset.mem_Icc.mp ha).2
    have hb₁ := (Finset.mem_Icc.mp hb).2
    have ha₂ := (Finset.mem_Icc.mp ha').1
    have hb₂ := (Finset.mem_Icc.mp hb').1
    omega

theorem AscendingRowStack.connected {h : ℕ} {rows : Fin h → RowInterval}
    {first last : Fin h} (shape : AscendingRowStack rows first last) :
    (cellGraph (rowStack rows)).Connected := by
  apply rowStack_connected rows (Nat.zero_lt_of_lt first.isLt)
  intro i j step
  have h : i < j := by change i.val < j.val; omega
  by_cases bottom : i < first
  · refine ⟨shape.bottom,by rw [shape.below _ bottom]; exact Finset.mem_singleton_self _,?_⟩
    by_cases e : j < first
    · rw [shape.below _ e]
      exact Finset.mem_singleton_self _
    · have e' : j = first := Fin.ext (by
        change ¬ j.val < first.val at e
        change i.val < first.val at bottom
        omega)
      rw [e']
      exact shape.bottomIn
  by_cases top : last < j
  · refine ⟨shape.top,?_,by rw [shape.above _ top]; exact Finset.mem_singleton_self _⟩
    by_cases e : last < i
    · rw [shape.above _ e]
      exact Finset.mem_singleton_self _
    · have e' : i = last := Fin.ext (by
        change ¬ last.val < i.val at e
        change last.val < j.val at top
        omega)
      rw [e']
      exact shape.topIn
  have eq : (rows i).right = (rows j).left :=
    shape.adjacent i j (le_of_not_gt bottom) (le_of_not_gt top) step
  refine ⟨(rows i).right,Finset.mem_Icc.mpr ⟨(rows i).nonempty,le_rfl⟩,?_⟩
  rw [eq]
  exact Finset.mem_Icc.mpr ⟨le_rfl,(rows j).nonempty⟩

private theorem stack_row_occupied {h : ℕ} (rows : Fin h → RowInterval) (i : Fin h) :
    (rowCells (rowStack rows) i.val).Nonempty := by
  rw [rowStack_row]
  exact ⟨(rows i).left, Finset.mem_Icc.mpr ⟨le_rfl,(rows i).nonempty⟩⟩

private theorem stack_intermediate_singleton {h : ℕ} {rows : Fin h → RowInterval} {i j : Fin h}
    (singles : ∀ t : Fin h, i < t → t < j → ¬ (rows t).wide) :
    ∀ y : ℤ, (i.val : ℤ) < y → y < j.val → (rowCells (rowStack rows) y).card = 1 := by
  intro y lo hi
  let t : Fin h := ⟨y.toNat,by have h := j.isLt; omega⟩
  have eq : (t.val : ℤ) = y := by dsimp [t]; omega
  rw [← eq,rowStack_row]
  exact narrow_interval_card _ (singles t (show i.val < t.val by omega) (show t.val < j.val by omega))

theorem bottom_tail {h : ℕ} {rows : Fin h → RowInterval} (first : Fin h)
    (ht : tree37 (rowStack rows)) (conn : (cellGraph (rowStack rows)).Connected)
    (narrow : ∀ i : Fin h, i < first → ¬ (rows i).wide) :
    ∃ x ∈ (rows first).columns, (∀ i : Fin h, i < first → (rows i).columns = {x}) ∧
      (first.val = 0 → x = (rows first).left) := by
  let zero : Fin h := ⟨0,Nat.zero_lt_of_lt first.isLt⟩
  by_cases hz : first.val = 0
  · refine ⟨(rows first).left,Finset.mem_Icc.mpr ⟨le_rfl,(rows first).nonempty⟩,?_,fun _ => rfl⟩
    intro i hi
    have hi' : i.val < first.val := hi
    omega
  · have less : zero < first := by change 0 < first.val; omega
    obtain ⟨x,hZ,hFirst,hm⟩ := singleton_bridge_stack ht conn
      (show (zero.val : ℤ) < first.val from by exact_mod_cast less)
      (stack_row_occupied rows zero) (stack_row_occupied rows first)
      (stack_intermediate_singleton (fun t _ hf => narrow t hf))
    rw [rowStack_row] at hZ hFirst
    refine ⟨x,hFirst,fun i hi => ?_,fun e => (hz e).elim⟩
    by_cases eq : i = zero
    · subst i
      have sz := narrow_interval_card (rows zero) (narrow zero less)
      exact Finset.card_eq_one.mp sz |>.elim (fun e he => by
        have hx := hZ
        rw [he, Finset.mem_singleton] at hx
        rwa [hx] )
    · have pos : zero < i := lt_of_le_of_ne (show zero.val ≤ i.val by exact Nat.zero_le _) (Ne.symm eq)
      have h := hm i.val (by exact_mod_cast pos) (by exact_mod_cast hi)
      rwa [rowStack_row] at h

theorem top_tail {h : ℕ} {rows : Fin h → RowInterval} (last : Fin h)
    (ht : tree37 (rowStack rows)) (conn : (cellGraph (rowStack rows)).Connected)
    (narrow : ∀ i : Fin h, last < i → ¬ (rows i).wide) :
    ∃ x ∈ (rows last).columns, (∀ i : Fin h, last < i → (rows i).columns = {x}) ∧
      (last.val+1 = h → x = (rows last).left) := by
  let endRow : Fin h := ⟨h-1, by have h := last.isLt; omega⟩
  by_cases he : last.val+1 = h
  · refine ⟨(rows last).left,Finset.mem_Icc.mpr ⟨le_rfl,(rows last).nonempty⟩,?_,fun _ => rfl⟩
    intro i hi
    have hh : last.val < i.val := hi
    have hi := i.isLt
    omega
  · have less : last < endRow := by change last.val < h-1; have h := last.isLt; omega
    obtain ⟨x,hLast,hE,hm⟩ := singleton_bridge_stack ht conn
      (show (last.val : ℤ) < endRow.val from by exact_mod_cast less)
      (stack_row_occupied rows last) (stack_row_occupied rows endRow)
      (stack_intermediate_singleton (fun t hf _ => narrow t hf))
    rw [rowStack_row] at hLast hE
    refine ⟨x,hLast,fun i hi => ?_,fun e => (he e).elim⟩
    by_cases eq : i = endRow
    · subst i
      have sz := narrow_interval_card (rows endRow) (narrow endRow less)
      obtain ⟨e,h⟩ := Finset.card_eq_one.mp sz
      rw [h,Finset.mem_singleton] at hE
      rwa [hE]
    · have up : i ≤ endRow := by change i.val ≤ h-1; have h := i.isLt; omega
      have hs : i < endRow := lt_of_le_of_ne up eq
      have hm' := hm i.val (by exact_mod_cast hi) (by exact_mod_cast hs)
      rwa [rowStack_row] at hm'

/-- The first and last wide rows determine the singleton tails of a profile. -/
theorem ascending_stack_of_core {h : ℕ} {rows : Fin h → RowInterval} {first last : Fin h}
    (ht : tree37 (rowStack rows)) (conn : (cellGraph (rowStack rows)).Connected)
    (hf : (rows first).wide) (hl : (rows last).wide) (range : first ≤ last)
    (bounds : ∀ i, (rows i).wide → first ≤ i ∧ i ≤ last)
    (allAsc : ∀ i j, ConsecutiveWide rows i j → (rows i).ascending (rows j)) :
    ∃ a : AscendingRowStack rows first last,
      (first.val = 0 → a.bottom = (rows first).left) ∧
      (last.val+1 = h → a.top = (rows last).left) := by
  obtain ⟨u,hu,hU,zeroU⟩ := bottom_tail first ht conn
    (fun i hi wide => (not_le_of_gt hi) (bounds i wide).1)
  obtain ⟨v,hv,hV,zeroV⟩ := top_tail last ht conn
    (fun i hi wide => (not_le_of_gt hi) (bounds i wide).2)
  refine ⟨⟨range,u,v,hu,hv,hU,hV,?_⟩,zeroU,zeroV⟩
  intro i j lo hi e
  exact core_rows_ascending ht conn hf hl lo hi e allAsc

def reflectedInterval (a : RowInterval) : RowInterval :=
  ⟨-a.right,-a.left,by have h := a.nonempty; omega⟩

theorem reflectedInterval_wide (a : RowInterval) :
    (reflectedInterval a).wide ↔ a.wide := by
  simp [reflectedInterval,RowInterval.wide]

theorem reflectedInterval_ascending (a b : RowInterval) :
    (reflectedInterval a).ascending (reflectedInterval b) ↔ a.descending b := by
  simp [reflectedInterval,RowInterval.ascending,RowInterval.descending,eq_comm]

theorem rowStack_reflect {h : ℕ} (rows : Fin h → RowInterval) :
    rowStack (fun i => reflectedInterval (rows i)) = F37 (rowStack rows) := by
  have image (p : Cell37) : p ∈ F37 (rowStack rows) ↔ reflect37 p ∈ rowStack rows := by
    simp only [F37,Finset.mem_image]
    constructor
    · rintro ⟨q,hq,rfl⟩
      have e : reflect37 (reflect37 q) = q := by simp [reflect37]
      rwa [e]
    · exact fun h => ⟨_,h,by simp [reflect37]⟩
  ext p
  rw [image,mem_rowStack,mem_rowStack]
  simp only [reflect37,RowInterval.columns,Finset.mem_Icc,reflectedInterval]
  constructor <;> rintro ⟨i,hp,lo,hi⟩ <;> exact ⟨i,hp,by omega,by omega⟩

private theorem reflected_stack_connected {s : Shape37} (h : (cellGraph s).Connected) :
    (cellGraph (F37 s)).Connected := by
  let map : cellGraph s →g cellGraph (F37 s) := {
    toFun := fun p => ⟨reflect37 p.1,Finset.mem_image_of_mem _ p.2⟩
    map_rel' := by
      intro p q e
      have ht : latticeAdj p.1 q.1 := e
      change latticeAdj (reflect37 p.1) (reflect37 q.1)
      simp only [latticeAdj,reflect37] at *
      rcases ht with e | e | e | e <;> omega }
  apply h.map map
  intro p
  obtain ⟨q,hq,e⟩ := Finset.mem_image.mp p.2
  exact ⟨⟨q,hq⟩,Subtype.ext e⟩

private theorem consecutive_reflect {h : ℕ} {rows : Fin h → RowInterval} {i j : Fin h} :
    ConsecutiveWide (fun k => reflectedInterval (rows k)) i j ↔ ConsecutiveWide rows i j := by
  simp only [ConsecutiveWide,reflectedInterval_wide]

private theorem following_wide {h : ℕ} {rows : Fin h → RowInterval}
    {i j : Fin h} (wi : (rows i).wide) (wj : (rows j).wide) (lt : i < j) :
    ∃ t, ConsecutiveWide rows i t := by
  classical
  let later : Finset (Fin h) := Finset.univ.filter fun t => i < t ∧ (rows t).wide
  have hn : later.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,wj⟩⟩
  let t := later.min' hn
  have fit := (Finset.mem_filter.mp (Finset.min'_mem later hn)).2
  refine ⟨t,fit.1,wi,fit.2,fun p hp ht wp => ?_⟩
  have hm : p ∈ later := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,wp⟩
  exact (not_le_of_gt ht) (Finset.min'_le _ _ hm)

/-- A nonempty wide-row core is ascending or becomes ascending when
reflected. For a single wide row, the ascending case always applies. -/
theorem wide_core_ascending_or_reflected {h : ℕ} {rows : Fin h → RowInterval}
    (ht : tree37 (rowStack rows)) (conn : (cellGraph (rowStack rows)).Connected)
    (someWide : ∃ i, (rows i).wide) :
    ∃ first last : Fin h, (rows first).wide ∧ (rows last).wide ∧
      (∀ i, (rows i).wide → first ≤ i ∧ i ≤ last) ∧
      ((Nonempty (AscendingRowStack rows first last)) ∨
        (first < last ∧ Nonempty (AscendingRowStack (fun i => reflectedInterval (rows i)) first last))) := by
  classical
  let wide : Finset (Fin h) := Finset.univ.filter fun i => (rows i).wide
  have hn : wide.Nonempty := by
    obtain ⟨i,hi⟩ := someWide
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let first := wide.min' hn
  let last := wide.max' hn
  have hf := (Finset.mem_filter.mp (Finset.min'_mem wide hn)).2
  have hl := (Finset.mem_filter.mp (Finset.max'_mem wide hn)).2
  have ranges (i : Fin h) (hi : (rows i).wide) : first ≤ i ∧ i ≤ last := by
    have mem : i ∈ wide := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    exact ⟨Finset.min'_le _ _ mem,Finset.le_max' _ _ mem⟩
  have fl := (ranges first hf).2
  refine ⟨first,last,hf,hl,ranges,?_⟩
  by_cases hsame : first = last
  · left
    obtain ⟨a,_⟩ := ascending_stack_of_core ht conn hf hl fl ranges (fun i j hp => by
      have h₁ := (ranges i hp.2.1).1
      have h₂ := (ranges j hp.2.2.1).2
      exact (not_lt_of_ge (h₂.trans (hsame.symm ▸ h₁))) hp.1 |>.elim)
    exact ⟨a⟩
  · have fstLt := lt_of_le_of_ne fl hsame
    obtain ⟨second,hsecond⟩ := following_wide hf hl fstLt
    by_cases lead : (rows first).ascending (rows second)
    · left
      have all (i j : Fin h) (pair : ConsecutiveWide rows i j) : (rows i).ascending (rows j) :=
        (wide_orientation_constant ht conn hsecond (fun i hi => (ranges i hi).1) pair).mpr lead
      obtain ⟨a,_⟩ := ascending_stack_of_core ht conn hf hl fl ranges all
      exact ⟨a⟩
    · right
      refine ⟨fstLt,?_⟩
      let reflected := fun i : Fin h => reflectedInterval (rows i)
      have eq : rowStack reflected = F37 (rowStack rows) := rowStack_reflect rows
      have ht' : tree37 (rowStack reflected) := eq.symm ▸ tree_reflect ht
      have conn' : (cellGraph (rowStack reflected)).Connected := eq.symm ▸ reflected_stack_connected conn
      have all (i j : Fin h) (h : ConsecutiveWide reflected i j) :
          (reflected i).ascending (reflected j) := by
        have hp := consecutive_reflect.mp h
        apply (reflectedInterval_ascending _ _).mpr
        exact (stack_wide_pair_direction ht conn hp).resolve_left
          (fun h => lead ((wide_orientation_constant ht conn hsecond
            (fun i hi => (ranges i hi).1) hp).mp h))
      obtain ⟨a,_⟩ := ascending_stack_of_core ht' conn' ((reflectedInterval_wide _).mpr hf)
        ((reflectedInterval_wide _).mpr hl) fl
        (fun i h => ranges i ((reflectedInterval_wide _).mp h)) all
      exact ⟨a⟩

theorem rowInterval_eq_of_columns {a b : RowInterval} (h : a.columns = b.columns) : a = b := by
  have inA₁ : a.left ∈ a.columns := Finset.mem_Icc.mpr ⟨le_rfl,a.nonempty⟩
  have inA₂ : a.right ∈ a.columns := Finset.mem_Icc.mpr ⟨a.nonempty,le_rfl⟩
  have inB₁ : b.left ∈ b.columns := Finset.mem_Icc.mpr ⟨le_rfl,b.nonempty⟩
  have inB₂ : b.right ∈ b.columns := Finset.mem_Icc.mpr ⟨b.nonempty,le_rfl⟩
  have a₁ : b.left ≤ a.left := (Finset.mem_Icc.mp (show a.left ∈ b.columns from h ▸ inA₁)).1
  have a₂ : a.right ≤ b.right := (Finset.mem_Icc.mp (show a.right ∈ b.columns from h ▸ inA₂)).2
  have b₁ : a.left ≤ b.left := (Finset.mem_Icc.mp (show b.left ∈ a.columns from h.symm ▸ inB₁)).1
  have b₂ : b.right ≤ a.right := (Finset.mem_Icc.mp (show b.right ∈ a.columns from h.symm ▸ inB₂)).2
  have left := le_antisymm b₁ a₁
  have right := le_antisymm a₂ b₂
  cases a with
  | mk al ar ha =>
    cases b with
    | mk bl br hb =>
      change al = bl at left
      change ar = br at right
      subst bl
      subst br
      rfl

theorem rowInterval_eq_of_width_left {a b : RowInterval}
    (width : a.columns.card = b.columns.card) (left : a.left = b.left) : a = b := by
  rw [interval_card,interval_card] at width
  have bounds := a.nonempty
  have bounds' := b.nonempty
  have e : a.right = b.right := by omega
  cases a
  cases b
  congr

theorem ascending_core_unique {h : ℕ} {u v : Fin h} {rows cols : Fin h → RowInterval}
    (a : AscendingRowStack rows u v) (b : AscendingRowStack cols u v)
    (left : (rows u).left = (cols u).left)
    (width : ∀ i, u ≤ i → i ≤ v → (rows i).columns.card = (cols i).columns.card) :
    ∀ i : Fin h, u ≤ i → i ≤ v → rows i = cols i := by
  suffices aux : ∀ n : ℕ, ∀ i : Fin h, i.val = n → u ≤ i → i ≤ v → rows i = cols i by
    exact fun i => aux i.val i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i he lo hi
    by_cases hz : i = u
    · subst i
      exact rowInterval_eq_of_width_left (width u le_rfl hi) left
    · have hu : u.val < i.val := lt_of_le_of_ne lo (fun h => hz (Fin.ext h).symm)
      let prev : Fin h := ⟨i.val-1,by have hi := i.isLt; omega⟩
      have pLo : u ≤ prev := by change u.val ≤ i.val-1; omega
      have pLt : prev < i := by change i.val-1 < i.val; omega
      have pHi : prev ≤ v := pLt.le.trans hi
      have pEq := ih prev.val (by rw [← he]; exact pLt) prev rfl pLo pHi
      have step : i.val = prev.val+1 := by dsimp [prev]; omega
      have eqA : (rows prev).right = (rows i).left := a.adjacent prev i pLo hi step
      have eqB : (cols prev).right = (cols i).left := b.adjacent prev i pLo hi step
      exact rowInterval_eq_of_width_left (width i lo hi)
        (eqA.symm.trans ((congrArg RowInterval.right pEq).trans eqB))

/-- The widths of the core and the two singleton attachment columns determine
an ascending row profile once its first left endpoint is fixed. -/
theorem ascending_profile_unique {h : ℕ} {u v : Fin h} {rows cols : Fin h → RowInterval}
    (a : AscendingRowStack rows u v) (b : AscendingRowStack cols u v)
    (left : (rows u).left = (cols u).left)
    (width : ∀ i, u ≤ i → i ≤ v → (rows i).columns.card = (cols i).columns.card)
    (lower : u.val ≠ 0 → a.bottom = b.bottom)
    (upper : v.val+1 ≠ h → a.top = b.top) : rows = cols := by
  have sameCore := ascending_core_unique a b left width
  funext i
  by_cases hlo : i < u
  · have ne : u.val ≠ 0 := by have h : i.val < u.val := hlo; omega
    apply rowInterval_eq_of_columns
    rw [a.below _ hlo,b.below _ hlo, lower ne]
  by_cases hhi : v < i
  · have ne : v.val+1 ≠ h := by have h : v.val < i.val := hhi; have hi := i.isLt; omega
    apply rowInterval_eq_of_columns
    rw [a.above _ hhi,b.above _ hhi,upper ne]
  exact sameCore i (le_of_not_gt hlo) (le_of_not_gt hhi)

end PolyominoCount
