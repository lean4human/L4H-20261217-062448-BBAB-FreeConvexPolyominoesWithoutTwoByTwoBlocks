import AscendingRowStack
import DiagonalReflectionCount

namespace PolyominoCount

open SimpleGraph

abbrev PositiveWidth := {w : ℕ // 0 < w}

abbrev RowTail (w : ℕ) := Option (PositiveWidth × Fin w)

def tailHeight {w : ℕ} : RowTail w → ℕ
  | none => 0
  | some (n,_) => n.val

def tailColumn {w : ℕ} : RowTail w → ℕ
  | none => 0
  | some (_,x) => x.val

theorem tailColumn_lt {w : ℕ} (hw : 0 < w) (t : RowTail w) : tailColumn t < w := by
  cases t with
  | none => exact hw
  | some p => exact p.2.isLt

structure RowCore where
  length : ℕ
  nonempty : 0 < length
  width : Fin length → PositiveWidth
  firstWide : 2 ≤ (width ⟨0,nonempty⟩).val
  lastWide : 2 ≤ (width ⟨length-1,by omega⟩).val

def RowCore.first (c : RowCore) : Fin c.length := ⟨0,c.nonempty⟩

def RowCore.last (c : RowCore) : Fin c.length := ⟨c.length-1,by have h := c.nonempty; omega⟩

def RowCore.initialWidth (c : RowCore) : ℕ := (c.width c.first).val
def RowCore.finalWidth (c : RowCore) : ℕ := (c.width c.last).val

structure CoreWithTails where
  core : RowCore
  bottom : RowTail core.initialWidth
  top : RowTail core.finalWidth

def CoreWithTails.height (a : CoreWithTails) : ℕ :=
  tailHeight a.bottom + a.core.length + tailHeight a.top

def CoreWithTails.first (a : CoreWithTails) : Fin a.height :=
  ⟨tailHeight a.bottom,by unfold height; have h := a.core.nonempty; omega⟩

def CoreWithTails.last (a : CoreWithTails) : Fin a.height :=
  ⟨tailHeight a.bottom+a.core.length-1,by unfold height; have h := a.core.nonempty; omega⟩

def RowCore.widthAt (c : RowCore) (i : ℕ) : PositiveWidth :=
  if h : i < c.length then c.width ⟨i,h⟩ else ⟨1,by decide⟩

def RowCore.leftAt (c : RowCore) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, ((c.widthAt j).val-1)

theorem RowCore.leftAt_succ (c : RowCore) (i : ℕ) :
    c.leftAt (i+1) = c.leftAt i + ((c.widthAt i).val-1) :=
  Finset.sum_range_succ _ _

def singletonRow (x : ℕ) : RowInterval := ⟨x,x,le_rfl⟩

theorem singletonRow_columns (x : ℕ) : (singletonRow x).columns = {(x : ℤ)} := by
  ext y
  rw [RowInterval.columns,Finset.mem_Icc,Finset.mem_singleton]
  exact ⟨fun h => le_antisymm h.2 h.1,fun e => e ▸ ⟨le_rfl,le_rfl⟩⟩

def coreRow (c : RowCore) (i : ℕ) : RowInterval :=
  ⟨c.leftAt i, (c.leftAt i+((c.widthAt i).val-1) : ℕ), by
    exact_mod_cast Nat.le_add_right (c.leftAt i) ((c.widthAt i).val-1)⟩

theorem coreRow_widthAt (c : RowCore) (i : ℕ) :
    (coreRow c i).columns.card = (c.widthAt i).val := by
  rw [interval_card]
  dsimp [coreRow]
  have h := (c.widthAt i).2
  omega

private theorem coreRow_step (c : RowCore) (i : ℕ) :
    (coreRow c i).ascending (coreRow c (i+1)) := by
  change ((c.leftAt i+((c.widthAt i).val-1) : ℕ) : ℤ) = (c.leftAt (i+1) : ℤ)
  exact_mod_cast (c.leftAt_succ i).symm

def codedRows (a : CoreWithTails) (i : Fin a.height) : RowInterval :=
  if i.val < tailHeight a.bottom then singletonRow (tailColumn a.bottom)
  else if tailHeight a.bottom + a.core.length ≤ i.val then
    singletonRow (a.core.leftAt (a.core.length-1)+tailColumn a.top)
  else coreRow a.core (i.val-tailHeight a.bottom)

theorem codedRows_inside (a : CoreWithTails) (i : Fin a.height) (lo : a.first ≤ i)
    (hi : i ≤ a.last) :
    codedRows a i = coreRow a.core (i.val-tailHeight a.bottom) := by
  unfold codedRows
  have h₁ : ¬ i.val < tailHeight a.bottom := not_lt.mpr lo
  have h₂ : ¬ tailHeight a.bottom + a.core.length ≤ i.val := by
    have h := a.core.nonempty
    change i.val ≤ tailHeight a.bottom+a.core.length-1 at hi
    omega
  rw [ite_eq_right h₁,ite_eq_right h₂]

private theorem codedRows_first (a : CoreWithTails) :
    codedRows a a.first = coreRow a.core 0 := by
  have h : a.first ≤ a.last := by
    change tailHeight a.bottom ≤ tailHeight a.bottom+a.core.length-1
    have h := a.core.nonempty
    omega
  rw [codedRows_inside a a.first le_rfl h]
  change coreRow a.core (tailHeight a.bottom-tailHeight a.bottom) = _
  rw [Nat.sub_self]

private theorem codedRows_last (a : CoreWithTails) :
    codedRows a a.last = coreRow a.core (a.core.length-1) := by
  have h : a.first ≤ a.last := by
    change tailHeight a.bottom ≤ tailHeight a.bottom+a.core.length-1
    have h := a.core.nonempty
    omega
  rw [codedRows_inside a a.last h le_rfl]
  have eq : a.last.val-tailHeight a.bottom = a.core.length-1 := by
    change tailHeight a.bottom+a.core.length-1-tailHeight a.bottom = _
    have h := a.core.nonempty
    omega
  rw [eq]

def codedRows_ascending (a : CoreWithTails) :
    AscendingRowStack (codedRows a) a.first a.last := by
  have h : a.first ≤ a.last := by
    change tailHeight a.bottom ≤ tailHeight a.bottom+a.core.length-1
    have h := a.core.nonempty
    omega
  refine ⟨h,tailColumn a.bottom,a.core.leftAt (a.core.length-1)+tailColumn a.top,?_,?_,?_,?_,?_⟩
  · rw [codedRows_first,RowInterval.columns,Finset.mem_Icc]
    have bound : tailColumn a.bottom < (a.core.width a.core.first).val :=
      tailColumn_lt (a.core.width a.core.first).2 a.bottom
    have width : a.core.widthAt 0 = a.core.width a.core.first := by
      simp [RowCore.widthAt,a.core.nonempty,RowCore.first]
    rw [show (coreRow a.core 0).left = 0 from by simp [coreRow,RowCore.leftAt]]
    have right : (coreRow a.core 0).right = ((a.core.width a.core.first).val-1 : ℕ) := by
      simp [coreRow,RowCore.leftAt,width]
    rw [right]
    refine ⟨by positivity,?_⟩
    exact_mod_cast (show tailColumn a.bottom ≤ (a.core.width a.core.first).val-1 by omega)
  · rw [codedRows_last,RowInterval.columns,Finset.mem_Icc]
    have bound : tailColumn a.top < (a.core.width a.core.last).val :=
      tailColumn_lt (a.core.width a.core.last).2 a.top
    have width : a.core.widthAt (a.core.length-1) = a.core.width a.core.last := by
      have here : a.core.length-1 < a.core.length := by have h := a.core.nonempty; omega
      simp [RowCore.widthAt,here,RowCore.last]
    dsimp [coreRow]
    rw [width]
    have hbound : tailColumn a.top ≤ (a.core.width a.core.last).val-1 := by omega
    constructor
    · exact le_add_of_nonneg_right (by positivity)
    · have hz : (tailColumn a.top : ℤ) ≤ (((a.core.width a.core.last).val-1 : ℕ) : ℤ) :=
        Int.ofNat_le.mpr hbound
      exact add_le_add (le_refl _) hz
  · intro i hi
    have h' : i.val < tailHeight a.bottom := hi
    rw [codedRows,ite_eq_left h',singletonRow_columns]
  · intro i hi
    have hn := a.core.nonempty
    have h' : ¬ i.val < tailHeight a.bottom := by
      change tailHeight a.bottom+a.core.length-1 < i.val at hi
      omega
    have ht : tailHeight a.bottom+a.core.length ≤ i.val := by
      change tailHeight a.bottom+a.core.length-1 < i.val at hi
      omega
    rw [codedRows,ite_eq_right h',ite_eq_left ht,singletonRow_columns]
    push_cast
    rfl
  · intro i j lo hi next
    have hlt : i ≤ j := by change i.val ≤ j.val; omega
    rw [codedRows_inside a i lo (hlt.trans hi),codedRows_inside a j (lo.trans hlt) hi]
    have eq : j.val-tailHeight a.bottom = i.val-tailHeight a.bottom+1 := by
      change tailHeight a.bottom ≤ i.val at lo
      omega
    rw [eq]
    exact coreRow_step a.core _

theorem codedStack_tree (a : CoreWithTails) : tree37 (rowStack (codedRows a)) :=
  (codedRows_ascending a).tree

theorem codedStack_connected (a : CoreWithTails) : (cellGraph (rowStack (codedRows a))).Connected :=
  (codedRows_ascending a).connected

def CoreWithTails.weight (a : CoreWithTails) : ℕ :=
  tailHeight a.bottom + (∑ i, (a.core.width i).val) + tailHeight a.top

theorem codedStack_card (a : CoreWithTails) :
    (rowStack (codedRows a)).card = a.weight := by
  let b := tailHeight a.bottom
  let w := a.core.length
  let t := tailHeight a.top
  let f (i : Fin (b+w+t)) := (codedRows a i).columns.card
  have hb : (∑ i : Fin b, f ((i.castAdd w).castAdd t)) = b := by
    calc
      _ = ∑ _i : Fin b, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [f,codedRows,Fin.val_castAdd,ite_eq_left (show i.val < tailHeight a.bottom from i.isLt),
          singletonRow_columns,Finset.card_singleton]
      _ = _ := by simp
  have hc : (∑ i : Fin w, f ((i.natAdd b).castAdd t)) = ∑ i, (a.core.width i).val := by
    apply Finset.sum_congr rfl
    intro i _
    have hi := i.isLt
    dsimp only [f,Fin.val_castAdd,Fin.val_natAdd]
    unfold codedRows
    simp only [Fin.val_castAdd,Fin.val_natAdd]
    rw [ite_eq_right (show ¬ b+i.val < b by omega),
      ite_eq_right (show ¬ b+w ≤ b+i.val by omega),Nat.add_sub_cancel_left,coreRow_widthAt]
    simp [RowCore.widthAt,hi,w]
  have ht : (∑ i : Fin t, f (i.natAdd (b+w))) = t := by
    calc
      _ = ∑ _i : Fin t, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro i _
        simp only [f,codedRows,Fin.val_natAdd]
        have lo : ¬ b+w+i.val < b := by omega
        have hi : b+w ≤ b+w+i.val := by omega
        rw [ite_eq_right lo,ite_eq_left hi,singletonRow_columns,Finset.card_singleton]
      _ = _ := by simp
  rw [rowStack_card]
  change (∑ i, f i) = a.weight
  rw [Fin.sum_univ_add,Fin.sum_univ_add,hb,hc,ht]
  rfl

theorem codedStack_normalized (a : CoreWithTails) :
    norm37 (rowStack (codedRows a)) = rowStack (codedRows a) := by
  apply normalized_of_zero_bounds
  · refine ⟨(0,a.first.val), (mem_rowStack _ _).mpr ⟨a.first,rfl,?_⟩,rfl⟩
    rw [codedRows_first,RowInterval.columns,Finset.mem_Icc]
    dsimp [coreRow,RowCore.leftAt]
    constructor <;> positivity
  · have hn : 0 < a.height := by
      have h := a.core.nonempty
      dsimp [CoreWithTails.height]
      omega
    let i : Fin a.height := ⟨0,hn⟩
    refine ⟨((codedRows a i).left,0),(mem_rowStack _ _).mpr ⟨i,rfl,?_⟩,rfl⟩
    exact Finset.mem_Icc.mpr ⟨le_rfl,(codedRows a i).nonempty⟩
  · intro p hp
    obtain ⟨i,hy,hx⟩ := (mem_rowStack _ _).mp hp
    have h := (Finset.mem_Icc.mp hx).1
    have lo : 0 ≤ (codedRows a i).left := by
      unfold codedRows
      split
      · exact Int.natCast_nonneg _
      · split
        · exact Int.natCast_nonneg _
        · exact Int.natCast_nonneg _
    exact ⟨lo.trans h,by omega⟩

def shiftRow (x : ℤ) (a : RowInterval) : RowInterval :=
  ⟨x+a.left,x+a.right,add_le_add (le_refl _) a.nonempty⟩

theorem mem_shiftRow (d : ℤ) (a : RowInterval) (x : ℤ) :
    x ∈ (shiftRow d a).columns ↔ x-d ∈ a.columns := by
  simp only [shiftRow,RowInterval.columns,Finset.mem_Icc]
  omega

theorem shift_row_card (d : ℤ) (a : RowInterval) :
    (shiftRow d a).columns.card = a.columns.card := by
  rw [interval_card,interval_card]
  dsimp [shiftRow]
  congr 1
  omega

theorem shift_stack (d : ℤ) {h : ℕ} (rows : Fin h → RowInterval) :
    rowStack (fun i => shiftRow d (rows i)) = translate37 (d,0) (rowStack rows) := by
  ext p
  rw [mem_rowStack,mem_translate,mem_rowStack]
  simp only [mem_shiftRow]
  constructor <;> rintro ⟨i,h₁,h₂⟩ <;> exact ⟨i,by omega,h₂⟩

def shift_ascending (d : ℤ) {h : ℕ} {rows : Fin h → RowInterval} {u v : Fin h}
    (a : AscendingRowStack rows u v) :
    AscendingRowStack (fun i => shiftRow d (rows i)) u v := by
  refine ⟨a.nonemptyCore,d+a.bottom,d+a.top,?_,?_,?_,?_,?_⟩
  · rw [mem_shiftRow]
    have he : d+a.bottom-d = a.bottom := by omega
    rw [he]
    exact a.bottomIn
  · rw [mem_shiftRow]
    have he : d+a.top-d = a.top := by omega
    rw [he]
    exact a.topIn
  · intro i hi
    ext x
    rw [mem_shiftRow,a.below i hi,Finset.mem_singleton,Finset.mem_singleton]
    omega
  · intro i hi
    ext x
    rw [mem_shiftRow,a.above i hi,Finset.mem_singleton,Finset.mem_singleton]
    omega
  · intro i j hi hj step
    have e : (rows i).right = (rows j).left := a.adjacent i j hi hj step
    change d+(rows i).right = d+(rows j).left
    rw [e]

theorem interval_card_positive (a : RowInterval) : 0 < a.columns.card := by
  apply Finset.card_pos.mpr
  exact ⟨a.left,Finset.mem_Icc.mpr ⟨le_rfl,a.nonempty⟩⟩

theorem wide_card {a : RowInterval} (h : a.wide) : 2 ≤ a.columns.card := by
  change a.left < a.right at h
  rw [interval_card]
  omega

/-- The width and offset of an attachment cell can be used as a finite index. -/
theorem column_mark_lt {a : RowInterval} {x : ℤ} (hx : x ∈ a.columns) :
    (x-a.left).toNat < a.columns.card := by
  rw [RowInterval.columns,Finset.mem_Icc] at hx
  rw [interval_card]
  omega

theorem rowStack_reindex {m n : ℕ} (e : m = n) (rows : Fin n → RowInterval) :
    rowStack (fun i => rows (Fin.cast e i)) = rowStack rows := by
  subst n
  rfl

private def makeTail (w len mark : ℕ) (bound : mark < w) : RowTail w :=
  if h : len = 0 then none else some (⟨len,Nat.pos_of_ne_zero h⟩,⟨mark,bound⟩)

private theorem makeTail_height (w len mark : ℕ) (h : mark < w) :
    tailHeight (makeTail w len mark h) = len := by
  by_cases e : len = 0 <;> simp [makeTail,e,tailHeight]

private theorem makeTail_column (w len mark : ℕ) (h : mark < w) (ne : len ≠ 0) :
    tailColumn (makeTail w len mark h) = mark := by
  simp [makeTail,ne,tailColumn]

theorem encode_ascending_zero {h : ℕ} {rows : Fin h → RowInterval} {u v : Fin h}
    (a : AscendingRowStack rows u v)
    (wu : (rows u).wide) (wv : (rows v).wide) (zero : (rows u).left = 0) :
    ∃ c : CoreWithTails, rowStack (codedRows c) = rowStack rows ∧
      c.core.length = v.val-u.val+1 := by
  have huv : u.val ≤ v.val := a.nonemptyCore
  let n := v.val-u.val+1
  have npos : 0 < n := by dsimp [n]; omega
  let fromCore (i : Fin n) : Fin h := ⟨u.val+i.val,by
    have hi := i.isLt
    have hv := v.isLt
    dsimp [n] at hi
    omega⟩
  let width (i : Fin n) : PositiveWidth :=
    ⟨(rows (fromCore i)).columns.card, interval_card_positive _⟩
  have first : fromCore ⟨0,npos⟩ = u := Fin.ext (Nat.add_zero _)
  have last : fromCore ⟨n-1,by omega⟩ = v := by
    apply Fin.ext
    change u.val+(n-1) = v.val
    dsimp [n]
    omega
  let core : RowCore := ⟨n,npos,width,by
    change 2 ≤ (rows (fromCore ⟨0,npos⟩)).columns.card
    rw [first]
    exact wide_card wu, by
    change 2 ≤ (rows (fromCore ⟨n-1,_⟩)).columns.card
    rw [last]
    exact wide_card wv⟩
  have wU : core.initialWidth = (rows u).columns.card := by
    change (rows (fromCore ⟨0,npos⟩)).columns.card = _
    rw [first]
  have wV : core.finalWidth = (rows v).columns.card := by
    change (rows (fromCore ⟨n-1,_⟩)).columns.card = _
    rw [last]
  let uSize := u.val
  let vSize := h-(v.val+1)
  let uMark := (a.bottom-(rows u).left).toNat
  let vMark := (a.top-(rows v).left).toNat
  have markU : uMark < core.initialWidth := by
    rw [wU]
    exact column_mark_lt a.bottomIn
  have markV : vMark < core.finalWidth := by
    rw [wV]
    exact column_mark_lt a.topIn
  let c : CoreWithTails := ⟨core,makeTail _ uSize uMark markU,makeTail _ vSize vMark markV⟩
  have hu : tailHeight c.bottom = u.val := makeTail_height _ _ _ _
  have hV : tailHeight c.top = vSize := makeTail_height _ _ _ _
  have height : c.height = h := by
    unfold CoreWithTails.height
    rw [hu,hV]
    change u.val+n+vSize = h
    dsimp [n,vSize]
    have hv := v.isLt
    omega
  have hfirst : Fin.cast height c.first = u := Fin.ext hu
  have hlast : Fin.cast height c.last = v := by
    apply Fin.ext
    change tailHeight c.bottom+n-1 = v.val
    rw [hu]
    dsimp [n]
    omega
  let old (i : Fin c.height) := rows (Fin.cast height i)
  let profile : AscendingRowStack old c.first c.last := {
    nonemptyCore := by
      change tailHeight c.bottom ≤ tailHeight c.bottom+n-1
      omega
    bottom := a.bottom
    top := a.top
    bottomIn := by change a.bottom ∈ (rows (Fin.cast height c.first)).columns; rw [hfirst]; exact a.bottomIn
    topIn := by change a.top ∈ (rows (Fin.cast height c.last)).columns; rw [hlast]; exact a.topIn
    below := fun i hi => a.below _ (by change i.val < u.val; change i.val < tailHeight c.bottom at hi; omega)
    above := fun i hi => a.above _ (by
      change v.val < i.val
      have hv := congrArg Fin.val hlast
      change c.last.val = v.val at hv
      change c.last.val < i.val at hi
      omega)
    adjacent := fun i j lo hi he => a.adjacent _ _ (by
      change u.val ≤ i.val
      change tailHeight c.bottom ≤ i.val at lo
      omega) (by
      change j.val ≤ v.val
      change j.val ≤ c.last.val at hi
      have hv := congrArg Fin.val hlast
      change c.last.val = v.val at hv
      omega) he
  }
  have hleft : (codedRows c c.first).left = (old c.first).left := by
    rw [codedRows_first]
    change (coreRow c.core 0).left = (rows (Fin.cast height c.first)).left
    rw [hfirst,zero]
    simp [coreRow,RowCore.leftAt]
  have widthEq (i : Fin c.height) (lo : c.first ≤ i) (hi : i ≤ c.last) :
      (codedRows c i).columns.card = (old i).columns.card := by
    rw [codedRows_inside _ _ lo hi,coreRow_widthAt,hu]
    have il : u.val ≤ i.val := by change tailHeight c.bottom ≤ i.val at lo; omega
    have ih : i.val ≤ v.val := by
      change i.val ≤ c.last.val at hi
      have hv := congrArg Fin.val hlast
      change c.last.val = v.val at hv
      omega
    have bound : i.val-u.val < n := by dsimp [n]; omega
    change (core.widthAt (i.val-u.val)).val = (rows (Fin.cast height i)).columns.card
    rw [RowCore.widthAt,dite_eq_left bound]
    change (rows (fromCore ⟨i.val-u.val,bound⟩)).columns.card =
      (rows (Fin.cast height i)).columns.card
    have e : fromCore ⟨i.val-u.val,bound⟩ = Fin.cast height i := Fin.ext (Nat.add_sub_of_le il)
    rw [e]
  let built := codedRows_ascending c
  have eCore := ascending_core_unique built profile hleft widthEq
  have bottom : c.first.val ≠ 0 → built.bottom = profile.bottom := by
    intro he
    have hn : uSize ≠ 0 := by change tailHeight c.bottom ≠ 0 at he; dsimp [uSize]; omega
    change (tailColumn c.bottom : ℤ) = a.bottom
    rw [show tailColumn c.bottom = uMark from makeTail_column _ _ _ _ hn]
    have left := (Finset.mem_Icc.mp a.bottomIn).1
    dsimp [uMark]
    omega
  have top : c.last.val+1 ≠ c.height → built.top = profile.top := by
    intro ne
    have he : vSize ≠ 0 := by
      have hv := congrArg Fin.val hlast
      change c.last.val = v.val at hv
      dsimp [vSize]
      omega
    have eLast := congrArg RowInterval.left (eCore c.last built.nonemptyCore le_rfl)
    rw [codedRows_last] at eLast
    change (c.core.leftAt (c.core.length-1) : ℤ) = (rows (Fin.cast height c.last)).left at eLast
    rw [hlast] at eLast
    change (c.core.leftAt (c.core.length-1) : ℤ)+(tailColumn c.top : ℤ) = a.top
    rw [eLast,show tailColumn c.top = vMark from makeTail_column _ _ _ _ he]
    have left := (Finset.mem_Icc.mp a.topIn).1
    dsimp [vMark]
    omega
  have out := ascending_profile_unique built profile hleft widthEq bottom top
  refine ⟨c,?_,rfl⟩
  rw [out]
  exact rowStack_reindex height rows

theorem encode_ascending {h : ℕ} {rows : Fin h → RowInterval} {u v : Fin h}
    (a : AscendingRowStack rows u v) (wu : (rows u).wide) (wv : (rows v).wide) :
    ∃ c : CoreWithTails, rowStack (codedRows c) = norm37 (rowStack rows) ∧
      c.core.length = v.val-u.val+1 := by
  let d := -(rows u).left
  let shift := fun i => shiftRow d (rows i)
  have wide (i : Fin h) (hi : (rows i).wide) : (shift i).wide := by
    dsimp [shift,shiftRow,RowInterval.wide] at *
    omega
  have left : (shift u).left = 0 := by dsimp [shift,shiftRow,d]; omega
  obtain ⟨c,hc,hn⟩ := encode_ascending_zero (shift_ascending d a) (wide u wu) (wide v wv) left
  have non : (rowStack rows).Nonempty := ⟨((rows u).left,u.val),
    (mem_rowStack _ _).mpr ⟨u,rfl,Finset.mem_Icc.mpr ⟨le_rfl,(rows u).nonempty⟩⟩⟩
  have eq : rowStack (codedRows c) = translate37 (d,0) (rowStack rows) :=
    hc.trans (shift_stack d rows)
  exact ⟨c,(codedStack_normalized c).symm.trans ((congrArg norm37 eq).trans (norm_translate _ non)),hn⟩

theorem rowStack_height_unique {h k : ℕ} {xs : Fin h → RowInterval} {ys : Fin k → RowInterval}
    (e : rowStack xs = rowStack ys) : h = k := by
  have bound {a b : ℕ} {left : Fin a → RowInterval} {right : Fin b → RowInterval}
      (he : rowStack left = rowStack right) : a ≤ b := by
    by_contra! hn
    let i : Fin a := ⟨b,hn⟩
    have p : ((left i).left,(b : ℤ)) ∈ rowStack left := (mem_rowStack _ _).mpr
      ⟨i,rfl,Finset.mem_Icc.mpr ⟨le_rfl,(left i).nonempty⟩⟩
    rw [he,mem_rowStack] at p
    obtain ⟨j,hj,_⟩ := p
    have hi := j.isLt
    change (b : ℤ) = j.val at hj
    omega
  exact le_antisymm (bound e) (bound e.symm)

theorem rowStack_injective (h : ℕ) : Function.Injective (@rowStack h) := by
  intro x y h
  funext i
  apply rowInterval_eq_of_columns
  rw [← rowStack_row x i, h, rowStack_row]

theorem codedRows_first_wide (a : CoreWithTails) : (codedRows a a.first).wide := by
  rw [codedRows_first]
  unfold RowInterval.wide
  have w : 2 ≤ (a.core.widthAt 0).val := by
    unfold RowCore.widthAt
    rw [dite_eq_left a.core.nonempty]
    exact a.core.firstWide
  dsimp [coreRow]
  omega

theorem codedRows_last_wide (a : CoreWithTails) : (codedRows a a.last).wide := by
  rw [codedRows_last]
  unfold RowInterval.wide
  have non := a.core.nonempty
  have w : 2 ≤ (a.core.widthAt (a.core.length-1)).val := by
    unfold RowCore.widthAt
    rw [dite_eq_left (by omega : a.core.length-1 < a.core.length)]
    exact a.core.lastWide
  dsimp [coreRow]
  omega

theorem codedRows_wide_bounds (a : CoreWithTails) {i : Fin a.height}
    (wide : (codedRows a i).wide) : a.first ≤ i ∧ i ≤ a.last := by
  have narrow (t : RowInterval) (x : ℤ) (e : t.columns = {x}) : ¬ t.wide := by
    intro hw
    have h := wide_card hw
    rw [e,Finset.card_singleton] at h
    omega
  refine ⟨?_,?_⟩
  · by_contra! h
    exact narrow _ _ ((codedRows_ascending a).below _ h) wide
  · by_contra! h
    exact narrow _ _ ((codedRows_ascending a).above _ h) wide

theorem coreWidth_recovered (c : CoreWithTails) (i : Fin c.core.length) :
    let r : Fin c.height := ⟨tailHeight c.bottom+i.val,by
      have h := i.isLt
      dsimp [CoreWithTails.height]
      omega⟩
    (codedRows c r).columns.card = (c.core.width i).val := by
  let r : Fin c.height := ⟨tailHeight c.bottom+i.val,by
    have h := i.isLt
    dsimp [CoreWithTails.height]
    omega⟩
  have lo : c.first ≤ r := by change tailHeight c.bottom ≤ tailHeight c.bottom+i.val; omega
  have hi : r ≤ c.last := by
    change tailHeight c.bottom+i.val ≤ tailHeight c.bottom+c.core.length-1
    have e := i.isLt
    omega
  change (codedRows c r).columns.card = _
  rw [codedRows_inside c r lo hi,coreRow_widthAt]
  change (c.core.widthAt (tailHeight c.bottom+i.val-tailHeight c.bottom)).val = _
  rw [Nat.add_sub_cancel_left,RowCore.widthAt,dite_eq_left i.isLt]

private theorem tail_extensional {w : ℕ} (a b : RowTail w)
    (height : tailHeight a = tailHeight b) (column : tailHeight a ≠ 0 → tailColumn a = tailColumn b) :
    a = b := by
  rcases a with a | a <;> rcases b with b | b
  · rfl
  · have e := b.1.2
    change 0 = b.1.val at height
    omega
  · have e := a.1.2
    change a.1.val = 0 at height
    omega
  · have hp : a.1 = b.1 := Subtype.ext height
    have hc : a.2 = b.2 := Fin.ext (column (Nat.ne_of_gt a.1.2))
    exact congrArg some (Prod.ext hp hc)

theorem same_stack_row {h k : ℕ} {xs : Fin h → RowInterval} {ys : Fin k → RowInterval}
    (e : rowStack xs = rowStack ys) {i : Fin h} {j : Fin k} (ij : i.val = j.val) :
    xs i = ys j := by
  have hk := rowStack_height_unique e
  subst k
  have ef := rowStack_injective _ e
  have ej : i = j := Fin.ext ij
  rw [ef,ej]

theorem codedStack_injective : Function.Injective (fun a : CoreWithTails => rowStack (codedRows a)) := by
  intro a b e
  have ht := rowStack_height_unique e
  have wf (i : Fin a.height) : (codedRows a i).wide →
      (codedRows b (i.cast ht)).wide := fun h =>
        (same_stack_row e (i := i) (j := i.cast ht) rfl) ▸ h
  have wb (i : Fin b.height) : (codedRows b i).wide →
      (codedRows a (i.cast ht.symm)).wide := fun h =>
        (same_stack_row e.symm (i := i) (j := i.cast ht.symm) rfl) ▸ h
  have ba := codedRows_wide_bounds b (wf _ (codedRows_first_wide a))
  have ab := codedRows_wide_bounds a (wb _ (codedRows_first_wide b))
  have ea : a.first.val = b.first.val := le_antisymm ab.1 ba.1
  have ba := codedRows_wide_bounds b (wf _ (codedRows_last_wide a))
  have ab := codedRows_wide_bounds a (wb _ (codedRows_last_wide b))
  have eb : a.last.val = b.last.val := le_antisymm ba.2 ab.2
  change tailHeight a.bottom = tailHeight b.bottom at ea
  change tailHeight a.bottom+a.core.length-1 = tailHeight b.bottom+b.core.length-1 at eb
  have an := a.core.nonempty
  have bn := b.core.nonempty
  have hl : a.core.length = b.core.length := by omega
  have hc : a.core = b.core := by
    have eqWidth (i : Fin a.core.length) : a.core.width i = b.core.width (i.cast hl) := by
      have ra := coreWidth_recovered a i
      have rb := coreWidth_recovered b (i.cast hl)
      dsimp only at ra rb
      apply Subtype.ext
      rw [← ra, ← rb]
      congr 2
      exact same_stack_row e (by change tailHeight a.bottom + i.val = tailHeight b.bottom + i.val; rw [ea])
    generalize hca : a.core = ca at hl eqWidth ⊢
    generalize hcb : b.core = cb at hl eqWidth ⊢
    rcases ca with ⟨len,ha,wa,_,_⟩
    rcases cb with ⟨len',hb,wb,_,_⟩
    change len = len' at hl
    subst len'
    have eq : wa = wb := funext eqWidth
    subst wb
    rfl
  have et : tailHeight a.top = tailHeight b.top := by
    change tailHeight a.bottom + a.core.length + tailHeight a.top =
      tailHeight b.bottom + b.core.length + tailHeight b.top at ht
    omega
  rcases a with ⟨ca,al,ar⟩
  rcases b with ⟨cb,bl,br⟩
  dsimp only at hc ea et
  subst cb
  suffices al = bl ∧ ar = br by obtain ⟨rfl,rfl⟩ := this; rfl
  constructor
  · apply tail_extensional _ _ ea
    intro ne
    let i : Fin (CoreWithTails.height ⟨ca,al,ar⟩) := ⟨0,by
      have h := ca.nonempty
      simp only [CoreWithTails.height]; omega⟩
    let j : Fin (CoreWithTails.height ⟨ca,bl,br⟩) := ⟨0,by
      have h := ca.nonempty
      simp only [CoreWithTails.height]; omega⟩
    have eq := same_stack_row e (show i.val = j.val from rfl)
    have la : i.val < tailHeight al := by dsimp [i]; omega
    have lb : j.val < tailHeight bl := by dsimp [j]; omega
    change (if i.val < tailHeight al then _ else _) = (if j.val < tailHeight bl then _ else _) at eq
    rw [ite_eq_left la,ite_eq_left lb] at eq
    have cols := congrArg RowInterval.left eq
    change (tailColumn al : ℤ) = (tailColumn bl : ℤ) at cols
    exact_mod_cast cols
  · apply tail_extensional _ _ et
    intro ne
    let i : Fin (CoreWithTails.height ⟨ca,al,ar⟩) := ⟨tailHeight al + ca.length,by
      simp only [CoreWithTails.height]; omega⟩
    let j : Fin (CoreWithTails.height ⟨ca,bl,br⟩) := ⟨tailHeight bl + ca.length,by
      simp only [CoreWithTails.height]; omega⟩
    have eq := same_stack_row e (show i.val = j.val from congrArg (· + ca.length) ea)
    have la : ¬ i.val < tailHeight al := by dsimp [i]; omega
    have lb : ¬ j.val < tailHeight bl := by dsimp [j]; omega
    change (if i.val < tailHeight al then _ else _) = (if j.val < tailHeight bl then _ else _) at eq
    rw [ite_eq_right la,ite_eq_right lb] at eq
    rw [ite_eq_left (show tailHeight al + ca.length ≤ i.val from le_rfl),
      ite_eq_left (show tailHeight bl + ca.length ≤ j.val from le_rfl)] at eq
    have cols := congrArg RowInterval.left eq
    change ((ca.leftAt (ca.length-1) + tailColumn ar : ℕ) : ℤ) =
      ((ca.leftAt (ca.length-1) + tailColumn br : ℕ) : ℤ) at cols
    omega

end PolyominoCount
