import RowEncoding
import PolyominoFixedCounts

namespace PolyominoCount

open DihedralGroup

private theorem norm_rowStack {h : ℕ} (rows : Fin h → RowInterval) (hh : 0 < h) :
    norm37 (rowStack rows) =
      rowStack (fun i => shiftRow (offset37 (rowStack rows)).1 (rows i)) := by
  rw [shift_stack]
  suffices (offset37 (rowStack rows)).2 = 0 by
    unfold norm37
    congr 1
    exact Prod.ext rfl this
  let i : Fin h := ⟨0,hh⟩
  have p : ((rows i).left,0) ∈ rowStack rows := (mem_rowStack _ _).mpr
    ⟨i,rfl,Finset.mem_Icc.mpr ⟨le_rfl,(rows i).nonempty⟩⟩
  have hn : (rowStack rows).Nonempty := ⟨_,p⟩
  have zero : (0 : ℤ) ∈ (rowStack rows).image Prod.snd := Finset.mem_image.mpr ⟨_,p,rfl⟩
  change -low37 Prod.snd (rowStack rows) = 0
  rw [low37,dite_eq_left hn,neg_eq_zero,Finset.min'_eq_iff]
  exact ⟨zero,by
    intro y hy
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj,_⟩ := (mem_rowStack _ _).mp hq
    rw [hj]
    positivity⟩

private def verticalRows (n : ℕ) : Fin n → RowInterval := fun _ => singletonRow 0

private theorem verticalTree (n : ℕ) : tree37 (rowStack (verticalRows n)) := by
  apply rowStack_tree
  · intro i j t _ _ x hx _
    exact hx
  · intro i j _ x y hx _ hy _
    simpa [verticalRows,singletonRow_columns] using
      (Finset.mem_singleton.mp (show x ∈ {(0 : ℤ)} by simpa [verticalRows,singletonRow_columns] using hx)).trans
        (Finset.mem_singleton.mp (show y ∈ {(0 : ℤ)} by simpa [verticalRows,singletonRow_columns] using hy)).symm

private theorem verticalConnected (k : ℕ) : (cellGraph (rowStack (verticalRows (k+1)))).Connected := by
  apply rowStack_connected _ (Nat.succ_pos _)
  exact fun _ _ _ => ⟨0,by simp [verticalRows,singletonRow_columns],by simp [verticalRows,singletonRow_columns]⟩

private theorem verticalCard (n : ℕ) : (rowStack (verticalRows n)).card = n := by
  simp [rowStack_card,verticalRows,singletonRow_columns]

private theorem verticalNormalized (k : ℕ) : norm37 (rowStack (verticalRows (k+1))) =
    rowStack (verticalRows (k+1)) := by
  have p : ((0,0) : Cell37) ∈ rowStack (verticalRows (k+1)) :=
    (mem_rowStack _ _).mpr ⟨0,rfl,by simp [verticalRows,singletonRow_columns]⟩
  apply normalized_of_zero_bounds ⟨_,p,rfl⟩ ⟨_,p,rfl⟩
  intro q hq
  obtain ⟨i,hy,hx⟩ := (mem_rowStack _ _).mp hq
  have x : q.1 = 0 := by simpa [verticalRows,singletonRow_columns] using hx
  rw [x,hy]
  exact ⟨le_rfl,Int.natCast_nonneg _⟩

private theorem narrow_stack_vertical {h : ℕ} {rows : Fin h → RowInterval}
    (hh : 0 < h) (conn : (cellGraph (rowStack rows)).Connected)
    (zero : ∃ i, (rows i).left = 0) (narrow : ∀ i, ¬(rows i).wide) :
    rows = verticalRows h := by
  have point (i : Fin h) : (rows i).columns = {(rows i).left} := by
    have hi := (rows i).nonempty
    have eq : (rows i).right = (rows i).left := by
      have hh := narrow i
      unfold RowInterval.wide at hh
      omega
    rw [RowInterval.columns,← eq,Finset.Icc_self]
  have step (i j : Fin h) (next : j.val = i.val+1) : (rows i).left = (rows j).left := by
    have a : ((rows i).left,(i.val : ℤ)) ∈ rowStack rows :=
      (mem_rowStack _ _).mpr ⟨i,rfl,by rw [point]; exact Finset.mem_singleton_self _⟩
    have b : ((rows j).left,(j.val : ℤ)) ∈ rowStack rows :=
      (mem_rowStack _ _).mpr ⟨j,rfl,by rw [point]; exact Finset.mem_singleton_self _⟩
    obtain ⟨x,hx,hy⟩ := column_of_vertical_bridge conn (i.val : ℤ) a b (by rfl) (by dsimp; omega)
    rw [← mem_rowCells, rowStack_row,point,Finset.mem_singleton] at hx
    rw [show (i.val : ℤ)+1 = j.val by omega,← mem_rowCells, rowStack_row,point,Finset.mem_singleton] at hy
    exact hx.symm.trans hy
  let first : Fin h := ⟨0,hh⟩
  have same (i : Fin h) : (rows i).left = (rows first).left := by
    obtain ⟨j,hj⟩ := i
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < h := Nat.lt_of_succ_lt hj
      exact (step ⟨j,hj'⟩ ⟨j+1,hj⟩ rfl).symm.trans (ih hj')
  obtain ⟨i,hi⟩ := zero
  have h0 := (same i).symm.trans hi
  funext j
  apply rowInterval_eq_of_columns
  rw [point,same,h0]
  exact (singletonRow_columns 0).symm

private theorem shifted_wide (d : ℤ) (r : RowInterval) :
    (shiftRow d r).wide ↔ r.wide := by
  dsimp [shiftRow,RowInterval.wide]
  omega

private theorem codedRows_endpoints (a : CoreWithTails) (ha : 1 < a.core.length) :
    (codedRows a a.first).right ≤ (codedRows a a.last).left := by
  have le : ∀ d, 1 ≤ d → (a.core.widthAt 0).val-1 ≤ a.core.leftAt d := by
    intro d
    induction d with
    | zero => omega
    | succ d ih =>
      cases d with
      | zero => simp [RowCore.leftAt]
      | succ d =>
        intro _
        rw [RowCore.leftAt_succ]
        exact (ih (by omega)).trans (Nat.le_add_right _ _)
  have wa := (codedRows_ascending a).nonemptyCore
  rw [codedRows_inside a _ le_rfl wa,codedRows_inside a _ wa le_rfl]
  have suba : a.first.val-tailHeight a.bottom = 0 := Nat.sub_self _
  have subb : a.last.val-tailHeight a.bottom = a.core.length-1 := by
    change tailHeight a.bottom+a.core.length-1-tailHeight a.bottom = _
    omega
  rw [suba,subb]
  change ((a.core.leftAt 0 + ((a.core.widthAt 0).val-1) : ℕ) : ℤ) ≤ a.core.leftAt (a.core.length-1)
  simp only [RowCore.leftAt,Finset.range_zero,Finset.sum_empty,zero_add] at ⊢
  exact_mod_cast le (a.core.length-1) (by omega)

private theorem upright_ne_reflected (a b : CoreWithTails) (hb : 1 < b.core.length) :
    rowStack (codedRows a) ≠ norm37 (F37 (rowStack (codedRows b))) := by
  rw [← rowStack_reflect]
  have bh : 0 < b.height := by
    have h := b.core.nonempty
    simp only [CoreWithTails.height]
    omega
  rw [norm_rowStack _ bh]
  let rows := fun i : Fin b.height => shiftRow
    (offset37 (rowStack (fun j => reflectedInterval (codedRows b j)))).1 (reflectedInterval (codedRows b i))
  change rowStack (codedRows a) ≠ rowStack rows
  intro e
  have he := rowStack_height_unique e
  have row_eq (i : Fin a.height) : codedRows a i = rows (i.cast he) :=
    same_stack_row e (i := i) (j := i.cast he) rfl
  have bw (i : Fin b.height) : (rows i).wide ↔ (codedRows b i).wide :=
    (shifted_wide _ _).trans (reflectedInterval_wide _)
  have aw (i : Fin a.height) : (codedRows a i).wide ↔ (codedRows b (i.cast he)).wide := by
    rw [row_eq,bw]
  have first1 := (codedRows_wide_bounds b ((aw _).mp (codedRows_first_wide a))).1
  have first2 := (codedRows_wide_bounds a ((aw (b.first.cast he.symm)).mpr
    (by simpa using codedRows_first_wide b))).1
  have last1 := (codedRows_wide_bounds b ((aw _).mp (codedRows_last_wide a))).2
  have last2 := (codedRows_wide_bounds a ((aw (b.last.cast he.symm)).mpr
    (by simpa using codedRows_last_wide b))).2
  have fst : a.first.val = b.first.val := le_antisymm first2 first1
  have lst : a.last.val = b.last.val := le_antisymm last1 last2
  have ha : 1 < a.core.length := by
    change tailHeight a.bottom = tailHeight b.bottom at fst
    change tailHeight a.bottom+a.core.length-1 = tailHeight b.bottom+b.core.length-1 at lst
    have h := a.core.nonempty
    omega
  have ua := codedRows_endpoints a ha
  have ub := codedRows_endpoints b hb
  have e1 := same_stack_row e fst
  have e2 := same_stack_row e lst
  rw [e1,e2] at ua
  have wf := (codedRows_first_wide b)
  have wl := (codedRows_last_wide b)
  dsimp [rows,shiftRow,reflectedInterval] at ua
  unfold RowInterval.wide at wf wl
  omega

private theorem vertical_ne_wide {h k : ℕ} {rows : Fin h → RowInterval} {i : Fin h}
    (wide : (rows i).wide) : rowStack (verticalRows k) ≠ rowStack rows := by
  intro e
  have ht := rowStack_height_unique e
  have he := same_stack_row e (i := i.cast ht.symm) (j := i) rfl
  rw [← he] at wide
  simp [verticalRows,singletonRow,RowInterval.wide] at wide

abbrev WeightedCore (n : ℕ) := {a : CoreWithTails // a.weight = n}

abbrev WeightedLongCore (n : ℕ) := {a : CoreWithTails // a.weight = n ∧ 1 < a.core.length}

private noncomputable def upright (k : ℕ) (a : WeightedCore (k+1)) : Eligible k :=
  ⟨rowStack (codedRows a.val), (mem_eligible_iff _ _).mpr
    ⟨(codedStack_card _).trans a.property,codedStack_connected _,codedStack_tree _,codedStack_normalized _⟩⟩

private noncomputable def vertical (k : ℕ) : Eligible k :=
  ⟨rowStack (verticalRows (k+1)), (mem_eligible_iff _ _).mpr
    ⟨verticalCard _,verticalConnected _,verticalTree _,verticalNormalized _⟩⟩

private theorem refl_shape {k : ℕ} (s : Eligible k) :
    ((sr 0 : DihedralGroup 4) • s).val = norm37 (F37 s.val) := rfl

private theorem reflection_involutive (k : ℕ) :
    Function.Involutive (fun s : Eligible k => (sr 0 : DihedralGroup 4) • s) := by
  intro s
  change (sr 0 : DihedralGroup 4) • ((sr 0 : DihedralGroup 4) • s) = s
  rw [← mul_smul, sr_mul_sr, sub_self]
  change (1 : DihedralGroup 4) • s = s
  exact one_smul _ _

private noncomputable def decodeRows (k : ℕ) :
    Unit ⊕ (WeightedCore (k+1) ⊕ WeightedLongCore (k+1)) → Eligible k
  | .inl _ => vertical k
  | .inr (.inl a) => upright k a
  | .inr (.inr a) => (sr 0 : DihedralGroup 4) • upright k ⟨a.val,a.property.1⟩

private theorem decodeRows_surjective (k : ℕ) : Function.Surjective (decodeRows k) := by
  intro s
  obtain ⟨size,conn,tree,norm⟩ := (mem_eligible_iff _ _).mp s.property
  have hn : s.val.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨h,rows,hh,eq,_,zero⟩ := row_stack_representation hn norm tree conn
  have t : tree37 (rowStack rows) := eq.symm ▸ tree
  have c : (cellGraph (rowStack rows)).Connected := eq.symm ▸ conn
  by_cases wide : ∃ i, (rows i).wide
  · obtain ⟨u,v,wu,wv,_,up | ⟨lt,down⟩⟩ := wide_core_ascending_or_reflected t c wide
    · obtain ⟨a,ha,_⟩ := encode_ascending up.some wu wv
      have out := ha.trans ((congrArg norm37 eq).trans norm)
      have w : a.weight = k+1 := by rw [← codedStack_card,out,size]
      exact ⟨.inr (.inl ⟨a,w⟩), Subtype.ext out⟩
    · obtain ⟨a,ha,len⟩ := encode_ascending down.some ((reflectedInterval_wide _).mpr wu)
        ((reflectedInterval_wide _).mpr wv)
      rw [rowStack_reflect,eq] at ha
      have out : rowStack (codedRows a) = ((sr 0 : DihedralGroup 4) • s).val :=
        ha.trans (refl_shape s).symm
      have w : a.weight = k+1 := by
        rw [← codedStack_card,out]
        exact ((mem_eligible_iff k _).mp ((sr 0 : DihedralGroup 4) • s).property).1
      have long : 1 < a.core.length := by
        change u.val < v.val at lt
        omega
      refine ⟨.inr (.inr ⟨a,w,long⟩),?_⟩
      change (sr 0 : DihedralGroup 4) • upright k ⟨a,w⟩ = s
      rw [show upright k ⟨a,w⟩ = (sr 0 : DihedralGroup 4) • s from Subtype.ext out]
      exact reflection_involutive k s
  · push Not at wide
    rw [narrow_stack_vertical hh c zero wide] at eq
    have hs := congrArg Finset.card eq
    rw [verticalCard,size] at hs
    refine ⟨.inl (),Subtype.ext ?_⟩
    change rowStack (verticalRows (k+1)) = s.val
    rw [← hs,eq]

private theorem vertical_fixed (k : ℕ) : (sr 0 : DihedralGroup 4) • vertical k = vertical k := by
  apply Subtype.ext
  rw [refl_shape]
  change norm37 (F37 (rowStack (verticalRows (k+1)))) = rowStack (verticalRows (k+1))
  have h : F37 (rowStack (verticalRows (k+1))) = rowStack (verticalRows (k+1)) := by
    rw [← rowStack_reflect]
    congr 1
  exact (congrArg norm37 h).trans (verticalNormalized k)

private theorem decodeRows_injective (k : ℕ) : Function.Injective (decodeRows k) := by
  have inj : Function.Injective (upright k) := by
    intro a b e
    exact Subtype.ext (codedStack_injective (congrArg Subtype.val e))
  have flip := (reflection_involutive k).injective
  have vertical_ne (a : WeightedCore (k+1)) : vertical k ≠ upright k a :=
    fun h => vertical_ne_wide (codedRows_first_wide a.val) (congrArg Subtype.val h)
  have mixed (a : WeightedCore (k+1)) (b : WeightedLongCore (k+1)) :
      upright k a ≠ (sr 0 : DihedralGroup 4) • upright k ⟨b.val,b.property.1⟩ :=
    fun h => upright_ne_reflected a.val b.val b.property.2 (congrArg Subtype.val h)
  have vertical_flip_ne (b : WeightedLongCore (k+1)) :
      vertical k ≠ (sr 0 : DihedralGroup 4) • upright k ⟨b.val,b.property.1⟩ := by
    intro e
    apply vertical_ne ⟨b.val,b.property.1⟩
    apply flip
    exact (vertical_fixed k).trans e
  rintro (⟨⟩ | a | a) (⟨⟩ | b | b) e
  · rfl
  · exact (vertical_ne b e).elim
  · exact (vertical_flip_ne b e).elim
  · exact (vertical_ne a e.symm).elim
  · rw [inj e]
  · exact (mixed a b e).elim
  · exact (vertical_flip_ne a e.symm).elim
  · exact (mixed b a e.symm).elim
  · have eq := inj (flip e)
    have he : a = b := Subtype.ext (congrArg (fun c : WeightedCore (k+1) => c.val) eq)
    rw [he]

noncomputable def rowShapeEquiv (k : ℕ) :
    Unit ⊕ (WeightedCore (k+1) ⊕ WeightedLongCore (k+1)) ≃ Eligible k :=
  Equiv.ofBijective (decodeRows k) ⟨decodeRows_injective k,decodeRows_surjective k⟩

end PolyominoCount
