import RowShapeCount
import RowSeries
import Mathlib.Combinatorics.Enumerative.Composition

namespace PolyominoCount

open PowerSeries

private abbrev Series := PowerSeries ℚ

private abbrev WeightFiber {α : Type} (w : α → ℕ) (n : ℕ) := {a : α // w a = n}

private noncomputable def weightSeries {α : Type} (w : α → ℕ) : Series :=
  PowerSeries.mk fun n => Nat.card (WeightFiber w n)

private theorem weightSeries_congr {α β : Type} (e : α ≃ β) (w : α → ℕ) (v : β → ℕ)
    (h : ∀ a, v (e a) = w a) : weightSeries w = weightSeries v := by
  ext n
  simp only [weightSeries,coeff_mk]
  exact_mod_cast Nat.card_congr (e.subtypeEquiv fun a => by rw [h a])

private def sumWeight {α β : Type} (w : α → ℕ) (v : β → ℕ) : α ⊕ β → ℕ :=
  Sum.elim w v

private def prodWeight {α β : Type} (w : α → ℕ) (v : β → ℕ) (p : α × β) : ℕ :=
  w p.1 + v p.2

private theorem weightSeries_sum {α β : Type} (w : α → ℕ) (v : β → ℕ)
    [∀ n, Finite (WeightFiber w n)] [∀ n, Finite (WeightFiber v n)] :
    weightSeries (sumWeight w v) = weightSeries w + weightSeries v := by
  ext n
  simp only [weightSeries,coeff_mk,map_add]
  have h := Nat.card_congr (Equiv.subtypeSum (α := α) (β := β) (p := fun a => sumWeight w v a = n))
  change Nat.card (WeightFiber (sumWeight w v) n) =
    Nat.card (WeightFiber w n ⊕ WeightFiber v n) at h
  rw [h,Nat.card_sum,Nat.cast_add]

private def productFiber {α β : Type} (w : α → ℕ) (v : β → ℕ) (n : ℕ) :
    WeightFiber (prodWeight w v) n ≃
      Σ s : ↥(Finset.antidiagonal n), WeightFiber w s.val.1 × WeightFiber v s.val.2 where
  toFun p :=
    ⟨⟨(w p.val.1,v p.val.2),Finset.mem_antidiagonal.mpr p.property⟩,⟨p.val.1,rfl⟩,⟨p.val.2,rfl⟩⟩
  invFun s := ⟨(s.2.1.val,s.2.2.val),by
    change w s.2.1.val + v s.2.2.val = n
    rw [s.2.1.property,s.2.2.property]
    exact Finset.mem_antidiagonal.mp s.1.property⟩
  left_inv p := by cases p; rfl
  right_inv := by
    rintro ⟨⟨⟨a,b⟩,hab⟩,⟨x,hx⟩,⟨y,hy⟩⟩
    dsimp at hx hy
    subst a b
    rfl

private theorem finiteWeightProduct {α β : Type} (w : α → ℕ) (v : β → ℕ)
    [∀ n, Finite (WeightFiber w n)] [∀ n, Finite (WeightFiber v n)] (n : ℕ) :
    Finite (WeightFiber (prodWeight w v) n) :=
  Finite.of_equiv _ (productFiber w v n).symm

private theorem weightSeries_product {α β : Type} (w : α → ℕ) (v : β → ℕ)
    [∀ n, Finite (WeightFiber w n)] [∀ n, Finite (WeightFiber v n)] :
    weightSeries (prodWeight w v) = weightSeries w * weightSeries v := by
  ext n
  rw [coeff_mul]
  simp only [weightSeries,coeff_mk]
  rw [Nat.card_congr (productFiber w v n),Nat.card_sigma,Nat.cast_sum]
  rw [Finset.sum_subtype (Finset.antidiagonal n) (fun _ => Iff.rfl)]
  exact Finset.sum_congr rfl fun p _ => by rw [Nat.card_prod,Nat.cast_mul]

private instance positiveFiberFinite (n : ℕ) :
    Finite (WeightFiber (fun p : PositiveWidth => p.val) n) := by
  apply Finite.of_injective (fun _ => ())
  rintro ⟨⟨a,_⟩,ha⟩ ⟨⟨b,_⟩,hb⟩ _
  change a = n at ha
  change b = n at hb
  subst a b
  rfl

private theorem weightSeries_positive : weightSeries (fun p : PositiveWidth => p.val) = rowTail := by
  ext n
  rw [weightSeries,coeff_mk]
  cases n with
  | zero =>
    have : IsEmpty (WeightFiber (fun p : PositiveWidth => p.val) 0) :=
      ⟨fun ⟨p,h⟩ => (Nat.ne_of_gt p.property) h⟩
    simp [rowTail,rowVariable,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    let : Unique (WeightFiber (fun p : PositiveWidth => p.val) (n+1)) :=
      ⟨⟨⟨⟨n+1,Nat.succ_pos _⟩,rfl⟩⟩, fun a => Subtype.ext (Subtype.ext a.property)⟩
    simp [rowTail,rowVariable,geometric,coeff_succ_X_mul]

private abbrev Width := {w : ℕ // 2 ≤ w}

private abbrev MarkedWidth (d : ℕ) := Σ w : Width, Fin d → Fin w.val

private def markedWeight (d : ℕ) (m : MarkedWidth d) : ℕ := m.1.val

private def markedFiber (d n : ℕ) (hn : 2 ≤ n) :
    WeightFiber (markedWeight d) n ≃ (Fin d → Fin n) where
  toFun a i := (a.val.2 i).cast a.property
  invFun f := ⟨⟨⟨n,hn⟩,f⟩,rfl⟩
  left_inv := by
    rintro ⟨⟨⟨w,hw⟩,f⟩,e⟩
    change w = n at e
    subst w
    rfl
  right_inv := by intro f; rfl

private instance markedFiberFinite (d n : ℕ) : Finite (WeightFiber (markedWeight d) n) := by
  by_cases h : 2 ≤ n
  · exact Finite.of_equiv _ (markedFiber d n h).symm
  · let : IsEmpty (WeightFiber (markedWeight d) n) :=
      ⟨fun a => h (a.property ▸ a.val.1.property)⟩
    infer_instance

private theorem markedCoeff (d n : ℕ) :
    coeff n (weightSeries (markedWeight d)) = if 2 ≤ n then (n : ℚ)^d else 0 := by
  simp only [weightSeries,coeff_mk]
  split_ifs with h
  · rw [Nat.card_congr (markedFiber d n h),Nat.card_fun,Nat.card_fin,Nat.card_fin,Nat.cast_pow]
  · have : IsEmpty (WeightFiber (markedWeight d) n) :=
      ⟨fun a => h (a.property ▸ a.val.1.property)⟩
    simp

private theorem weightSeries_width : weightSeries (markedWeight 0) = rowWidths := by
  ext n
  rw [markedCoeff]
  simp [rowWidths,rowVariable,coeff_X_pow_mul',geometric]

private theorem weightSeries_marked : weightSeries (markedWeight 1) = rowMarked := by
  ext n
  rw [markedCoeff]
  cases n with
  | zero => simp [rowMarked,rowVariable,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [rowMarked,map_sub,rowVariable,coeff_succ_X_mul,geom_power,
      show (2 : ℕ) = 1+1 from rfl,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk,coeff_X]
    cases n <;> simp [Nat.add_comm]

private theorem weightSeries_markedTwice : weightSeries (markedWeight 2) = rowMarkedTwice := by
  ext n
  rw [markedCoeff]
  cases n with
  | zero => simp [rowMarkedTwice,rowVariable,coeff_zero_eq_constantCoeff_apply,mul_assoc]
  | succ n =>
    rw [rowMarkedTwice,mul_assoc,map_sub,rowVariable,coeff_succ_X_mul,add_mul,one_mul,
      map_add,geom_power,show (3 : ℕ) = 2+1 from rfl,
      invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk,coeff_X]
    cases n with
    | zero => simp [coeff_zero_eq_constantCoeff_apply]
    | succ n =>
      rw [coeff_succ_X_mul,coeff_mk]
      simp only [show ∀ n : ℕ, 2 ≤ n+1+1 by omega,ite_true,
        show ∀ n : ℕ, n+1+1 ≠ 1 by omega,ite_false,sub_zero]
      have a := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq (2+n+1) 1)
      have b := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq (2+n) 1)
      simp only [Nat.choose_one_right,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one,
        Nat.cast_sub (by omega : 1 ≤ 2+n),Nat.cast_sub (by omega : 1 ≤ 2+n+1)] at a b ⊢
      rw [show 2+(n+1)=2+n+1 by omega]
      linear_combination -(a+b)/2

private theorem finiteWeightSum {α β : Type} (w : α → ℕ) (v : β → ℕ)
    [∀ n, Finite (WeightFiber w n)] [∀ n, Finite (WeightFiber v n)] (n : ℕ) :
    Finite (WeightFiber (sumWeight w v) n) :=
  Finite.of_equiv (WeightFiber w n ⊕ WeightFiber v n)
    (Equiv.subtypeSum (p := fun a => sumWeight w v a = n)).symm

private theorem finiteWeightCongr {α β : Type} (e : α ≃ β) (w : α → ℕ) (v : β → ℕ)
    (h : ∀ a, v (e a) = w a) (n : ℕ) [Finite (WeightFiber v n)] :
    Finite (WeightFiber w n) :=
  Finite.of_equiv (WeightFiber v n)
    (e.subtypeEquiv (p := fun a => w a = n) (q := fun b => v b = n) (fun a => by rw [h a])).symm

private def positiveWeight (a : PositiveWidth) : ℕ := a.val

private instance finitePositive (n : ℕ) : Finite (WeightFiber positiveWeight n) :=
  positiveFiberFinite n

private theorem positive_series : weightSeries positiveWeight = rowTail := weightSeries_positive

private abbrev EndRow := Σ w : Width, RowTail w.val

private def endWeight (a : EndRow) : ℕ := a.1.val + tailHeight a.2

private abbrev MarkedTail := PositiveWidth × MarkedWidth 1

private def markedTailWeight : MarkedTail → ℕ := prodWeight positiveWeight (markedWeight 1)

private instance finiteMarkedTail (n : ℕ) : Finite (WeightFiber markedTailWeight n) :=
  finiteWeightProduct _ _ n

private def endSplit : EndRow ≃ MarkedWidth 0 ⊕ MarkedTail where
  toFun
    | ⟨w,none⟩ => .inl ⟨w,Fin.elim0⟩
    | ⟨w,some (n,x)⟩ => .inr (n,⟨w,fun _ => x⟩)
  invFun
    | .inl ⟨w,_⟩ => ⟨w,none⟩
    | .inr (n,⟨w,f⟩) => ⟨w,some (n,f 0)⟩
  left_inv := by
    rintro ⟨w,_ | ⟨n,x⟩⟩ <;> rfl
  right_inv := by
    rintro (⟨w,f⟩ | ⟨n,w,f⟩)
    · have : f = Fin.elim0 := funext fun i => i.elim0
      subst f
      rfl
    · have : (fun _ => f 0) = f := funext fun i => congrArg f (Subsingleton.elim 0 i)
      change (Sum.inr (n,⟨w,fun _ => f 0⟩) : MarkedWidth 0 ⊕ MarkedTail) = Sum.inr (n,⟨w,f⟩)
      rw [this]

private theorem endSplit_weight (a : EndRow) :
    sumWeight (markedWeight 0) markedTailWeight (endSplit a) = endWeight a := by
  rcases a with ⟨w,_ | ⟨n,x⟩⟩ <;> simp [endSplit,sumWeight,endWeight,markedTailWeight,
    markedWeight,tailHeight,prodWeight,positiveWeight,Nat.add_comm]

private instance finiteEndRow (n : ℕ) : Finite (WeightFiber endWeight n) := by
  let : Finite (WeightFiber (sumWeight (markedWeight 0) markedTailWeight) n) := finiteWeightSum _ _ n
  exact finiteWeightCongr endSplit _ _ endSplit_weight n

private theorem weightSeries_end : weightSeries endWeight = rowWidths + rowTail*rowMarked := by
  rw [weightSeries_congr endSplit _ _ endSplit_weight,weightSeries_sum,weightSeries_width,
    markedTailWeight,weightSeries_product,positive_series,weightSeries_marked]

private abbrev SingleRow := Σ w : Width, RowTail w.val × RowTail w.val

private def singleWeight (a : SingleRow) : ℕ := tailHeight a.2.1+a.1.val+tailHeight a.2.2

private def sideWeight (_ : Bool) : ℕ := 0

private instance finiteSide (n : ℕ) : Finite (WeightFiber sideWeight n) := inferInstance

private abbrev TwiceMarkedTail := (PositiveWidth × PositiveWidth) × MarkedWidth 2

private def twiceMarkedTailWeight : TwiceMarkedTail → ℕ :=
  prodWeight (prodWeight positiveWeight positiveWeight) (markedWeight 2)

private instance finitePositivePair (n : ℕ) :
    Finite (WeightFiber (prodWeight positiveWeight positiveWeight) n) := finiteWeightProduct _ _ n

private instance finiteTwiceMarkedTail (n : ℕ) :
    Finite (WeightFiber twiceMarkedTailWeight n) := finiteWeightProduct _ _ n

private def singleSplit : SingleRow ≃ MarkedWidth 0 ⊕ (Bool × MarkedTail ⊕ TwiceMarkedTail) where
  toFun
    | ⟨w,none,none⟩ => .inl ⟨w,Fin.elim0⟩
    | ⟨w,some (n,x),none⟩ => .inr (.inl (false,n,⟨w,fun _ => x⟩))
    | ⟨w,none,some (n,x)⟩ => .inr (.inl (true,n,⟨w,fun _ => x⟩))
    | ⟨w,some (n,x),some (m,y)⟩ => .inr (.inr ((n,m),⟨w,![x,y]⟩))
  invFun
    | .inl ⟨w,_⟩ => ⟨w,none,none⟩
    | .inr (.inl (false,n,⟨w,f⟩)) => ⟨w,some (n,f 0),none⟩
    | .inr (.inl (true,n,⟨w,f⟩)) => ⟨w,none,some (n,f 0)⟩
    | .inr (.inr ((n,m),⟨w,f⟩)) => ⟨w,some (n,f 0),some (m,f 1)⟩
  left_inv := by
    rintro ⟨w,(_ | ⟨n,x⟩),(_ | ⟨m,y⟩)⟩ <;> rfl
  right_inv := by
    rintro (⟨w,f⟩ | ⟨side,n,w,f⟩ | ⟨⟨n,m⟩,w,f⟩)
    · have : f = Fin.elim0 := funext fun i => i.elim0
      subst f
      rfl
    · have h : (fun _ => f 0) = f := funext fun i => congrArg f (Subsingleton.elim 0 i)
      cases side
      · change (Sum.inr (Sum.inl (false,n,⟨w,fun _ => f 0⟩)) : MarkedWidth 0 ⊕
          (Bool × MarkedTail ⊕ TwiceMarkedTail)) = Sum.inr (Sum.inl (false,n,⟨w,f⟩))
        rw [h]
      · change (Sum.inr (Sum.inl (true,n,⟨w,fun _ => f 0⟩)) : MarkedWidth 0 ⊕
          (Bool × MarkedTail ⊕ TwiceMarkedTail)) = Sum.inr (Sum.inl (true,n,⟨w,f⟩))
        rw [h]
    · have h : ![f 0,f 1] = f := by
        funext i
        fin_cases i <;> rfl
      change (Sum.inr (Sum.inr ((n,m),⟨w,![f 0,f 1]⟩)) : MarkedWidth 0 ⊕
        (Bool × MarkedTail ⊕ TwiceMarkedTail)) = Sum.inr (Sum.inr ((n,m),⟨w,f⟩))
      rw [h]

private def singleSplitWeight : MarkedWidth 0 ⊕ (Bool × MarkedTail ⊕ TwiceMarkedTail) → ℕ :=
  sumWeight (markedWeight 0) (sumWeight (prodWeight sideWeight markedTailWeight) twiceMarkedTailWeight)

private theorem singleSplit_weight (a : SingleRow) : singleSplitWeight (singleSplit a) = singleWeight a := by
  rcases a with ⟨w,(_ | ⟨n,x⟩),(_ | ⟨m,y⟩)⟩ <;>
    dsimp [singleSplit,singleSplitWeight,sumWeight,singleWeight,twiceMarkedTailWeight,markedTailWeight,
      markedWeight,tailHeight,prodWeight,positiveWeight,sideWeight] <;> omega

private instance finiteSideTail (n : ℕ) :
    Finite (WeightFiber (prodWeight sideWeight markedTailWeight) n) := finiteWeightProduct _ _ n

private instance finiteSingleBranches (n : ℕ) :
    Finite (WeightFiber (sumWeight (prodWeight sideWeight markedTailWeight) twiceMarkedTailWeight) n) :=
  finiteWeightSum _ _ n

private instance finiteSingleRow (n : ℕ) : Finite (WeightFiber singleWeight n) := by
  let : Finite (WeightFiber singleSplitWeight n) := finiteWeightSum _ _ n
  exact finiteWeightCongr singleSplit _ _ singleSplit_weight n

private theorem weightSeries_side : weightSeries sideWeight = 2 := by
  ext n
  rw [weightSeries,coeff_mk,← show PowerSeries.C (2 : ℚ) = (2 : Series) from map_ofNat _ _,coeff_C]
  cases n with
  | zero =>
    let e : WeightFiber sideWeight 0 ≃ Bool := Equiv.subtypeUnivEquiv (fun _ => rfl)
    rw [Nat.card_congr e]
    norm_num [Nat.card_eq_fintype_card]
  | succ n =>
    let : IsEmpty (WeightFiber sideWeight (n+1)) := ⟨fun a => Nat.zero_ne_add_one n a.property⟩
    simp

private theorem weightSeries_single : weightSeries singleWeight =
    rowWidths + 2*rowTail*rowMarked + rowTail^2*rowMarkedTwice := by
  rw [weightSeries_congr singleSplit _ _ singleSplit_weight,singleSplitWeight,
    weightSeries_sum,weightSeries_sum,weightSeries_width,weightSeries_product,
    weightSeries_side,markedTailWeight,weightSeries_product,twiceMarkedTailWeight,
    weightSeries_product,weightSeries_product,positive_series,weightSeries_marked,
    weightSeries_markedTwice]
  ring

private def interiorsWeight (l : List PositiveWidth) : ℕ := (l.map Subtype.val).sum

private def interiorsFiber (n : ℕ) : WeightFiber interiorsWeight n ≃ Composition n where
  toFun l := ⟨l.val.map Subtype.val,by
    intro i hi
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hi
    exact w.property,l.property⟩
  invFun c := ⟨c.blocks.attach.map (fun x => ⟨x.val,c.blocks_pos x.property⟩),by
    simp [interiorsWeight,List.map_map,Function.comp_def]⟩
  left_inv := by
    intro l
    apply Subtype.ext
    change (l.val.map Subtype.val).attach.map _ = l.val
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp
  right_inv := by
    intro c
    ext1
    change (c.blocks.attach.map _).map Subtype.val = c.blocks
    simp [List.map_map,Function.comp_def]

private instance finiteInteriors (n : ℕ) : Finite (WeightFiber interiorsWeight n) :=
  Finite.of_equiv _ (interiorsFiber n).symm

private theorem weightSeries_interiors : 2*weightSeries interiorsWeight = 1+geometric 2 := by
  ext n
  simp only [coeff_ofNat_mul,weightSeries,coeff_mk,map_add,geometric,coeff_one]
  rw [Nat.card_congr (interiorsFiber n),Nat.card_eq_fintype_card,composition_card,Nat.cast_pow,Nat.cast_ofNat]
  cases n with
  | zero => norm_num
  | succ n => simp [pow_succ,mul_comm]

private abbrev InteriorTuple := Σ n, Fin n → PositiveWidth

private def tupleWeight (t : InteriorTuple) : ℕ := ∑ i, (t.2 i).val

private theorem tuple_equiv_weight (t : InteriorTuple) :
    interiorsWeight (List.equivSigmaTuple.symm t) = tupleWeight t := by
  rcases t with ⟨n,f⟩
  simp [interiorsWeight,tupleWeight,List.equivSigmaTuple,List.sum_ofFn]

private instance finiteInteriorTuple (n : ℕ) : Finite (WeightFiber tupleWeight n) :=
  finiteWeightCongr List.equivSigmaTuple.symm _ _ tuple_equiv_weight n

private theorem weightSeries_tuples : 2 * weightSeries tupleWeight = 1 + geometric 2 := by
  rw [weightSeries_congr List.equivSigmaTuple.symm _ _ tuple_equiv_weight]
  exact weightSeries_interiors

private abbrev LongRows := (EndRow × EndRow) × InteriorTuple

private def longWeight : LongRows → ℕ := prodWeight (prodWeight endWeight endWeight) tupleWeight

private instance finiteEndPair (n : ℕ) :
    Finite (WeightFiber (prodWeight endWeight endWeight) n) :=
  finiteWeightProduct _ _ n

private instance finiteLongRows (n : ℕ) : Finite (WeightFiber longWeight n) :=
  finiteWeightProduct _ _ n

private theorem weightSeries_long : 2 * weightSeries longWeight =
    (rowWidths+rowTail*rowMarked)^2 * (1+geometric 2) := by
  rw [longWeight,weightSeries_product,weightSeries_product,weightSeries_end,pow_two,← weightSeries_tuples]
  ring

private def widthPositive (w : Width) : PositiveWidth := ⟨w.val,by have h := w.property; omega⟩

private def oneRowCore (w : Width) : RowCore :=
  ⟨1,by decide,fun _ => widthPositive w,w.property,w.property⟩

private def manyRowCore (a b : Width) (n : ℕ) (mid : Fin n → PositiveWidth) : RowCore :=
  ⟨n+2,by omega,Fin.cons (widthPositive a) (Fin.snoc mid (widthPositive b)),
    by simpa [widthPositive] using a.property,
    by
      have e : (Fin.mk (n+2-1) (by omega) : Fin (n+2)) = (Fin.last n).succ := rfl
      rw [e,Fin.cons_succ,Fin.snoc_last]
      exact b.property⟩

private theorem many_initial (a b : Width) (n : ℕ) (mid : Fin n → PositiveWidth) :
    (manyRowCore a b n mid).initialWidth = a.val := by
  change ((Fin.cons (widthPositive a) (Fin.snoc mid (widthPositive b)) : Fin (n+2) → PositiveWidth) 0).val = _
  rw [Fin.cons_zero]
  rfl

private theorem many_final (a b : Width) (n : ℕ) (mid : Fin n → PositiveWidth) :
    (manyRowCore a b n mid).finalWidth = b.val := by
  change ((Fin.cons (widthPositive a) (Fin.snoc mid (widthPositive b)) : Fin (n+2) → PositiveWidth)
    (Fin.last n).succ).val = _
  rw [Fin.cons_succ,Fin.snoc_last]
  rfl

private def joinCore : SingleRow ⊕ LongRows → CoreWithTails
  | .inl ⟨w,b,t⟩ => ⟨oneRowCore w,b,t⟩
  | .inr ((⟨a,b⟩,⟨z,t⟩),⟨n,mid⟩) => ⟨manyRowCore a z n mid,
      cast (congrArg RowTail (many_initial a z n mid).symm) b,
      cast (congrArg RowTail (many_final a z n mid).symm) t⟩

private def splitCore (a : CoreWithTails) : SingleRow ⊕ LongRows := by
  rcases a with ⟨⟨len,pos,w,fw,lw⟩,b,t⟩
  match len with
  | 0 => exact (Nat.lt_irrefl 0 pos).elim
  | 1 =>
    refine .inl ⟨⟨(w 0).val,fw⟩,b,?_⟩
    exact t
  | n+2 =>
    let w₀ : Width := ⟨(w 0).val,fw⟩
    let w₁ : Width := ⟨(w (Fin.last (n+1))).val,lw⟩
    exact .inr ((⟨w₀,b⟩,⟨w₁,t⟩),⟨n,(fun i : Fin n => w i.castSucc.succ)⟩)

private theorem core_ext {a b : RowCore} (h : a.length = b.length)
    (w : ∀ i, a.width i = b.width (i.cast h)) : a = b := by
  rcases a with ⟨m,hm,f,fa,la⟩
  rcases b with ⟨n,hn,g,fb,lb⟩
  change m = n at h
  subst n
  have e : f = g := funext w
  subst g
  rfl

private theorem tails_ext {a b : CoreWithTails} (h : a.core = b.core)
    (hb : HEq a.bottom b.bottom) (ht : HEq a.top b.top) : a = b := by
  rcases a with ⟨a,l,r⟩
  rcases b with ⟨b,s,t⟩
  change a = b at h
  subst b
  have ls : l = s := eq_of_heq hb
  have rt : r = t := eq_of_heq ht
  subst s t
  rfl

private theorem join_split (a : CoreWithTails) : joinCore (splitCore a) = a := by
  rcases a with ⟨⟨len,pos,w,fw,lw⟩,b,t⟩
  match len with
  | 0 => exact (Nat.lt_irrefl 0 pos).elim
  | 1 =>
    apply tails_ext
    · refine core_ext ?_ ?_
      · rfl
      intro i
      change Fin 1 at i
      have e : i = (0 : Fin 1) := Subsingleton.elim _ _
      rw [e]
      exact Subtype.ext rfl
    · rfl
    · rfl
  | n+2 =>
    let a : Width := ⟨(w 0).val,fw⟩
    let z : Width := ⟨(w (Fin.last (n+1))).val,lw⟩
    let mid := (fun i : Fin n => w i.castSucc.succ)
    have h₀ : widthPositive a = w 0 := Subtype.ext rfl
    have h₁ : widthPositive z = w (Fin.last (n+1)) := Subtype.ext rfl
    apply tails_ext
    · refine core_ext ?_ ?_
      · rfl
      intro i
      change Fin (n+2) at i
      change (Fin.cons (widthPositive a) (Fin.snoc mid (widthPositive z)) :
        Fin (n+2) → PositiveWidth) i = w i
      have rest : (Fin.snoc mid (Fin.tail w (Fin.last n)) : Fin (n+1) → PositiveWidth) =
          Fin.tail w := Fin.snoc_init_self (Fin.tail w)
      rw [h₀,h₁,← show Fin.tail w (Fin.last n) = w (Fin.last (n+1)) from rfl,
        rest, Fin.cons_self_tail]
    · exact cast_heq (congrArg RowTail (many_initial a z n mid).symm) b
    · exact cast_heq (congrArg RowTail (many_final a z n mid).symm) t

private theorem split_join (a : SingleRow ⊕ LongRows) : splitCore (joinCore a) = a := by
  rcases a with ⟨w,b,t⟩ | ⟨⟨⟨u,b⟩,⟨v,t⟩⟩,⟨n,m⟩⟩
  · rfl
  · simp only [joinCore,splitCore,manyRowCore,Sum.inr.injEq,Prod.mk.injEq]
    constructor
    · constructor
      · exact Sigma.ext (Subtype.ext (many_initial u v n m))
          (cast_heq (congrArg RowTail (many_initial u v n m).symm) b)
      · exact Sigma.ext (Subtype.ext (many_final u v n m))
          (cast_heq (congrArg RowTail (many_final u v n m).symm) t)
    · refine Sigma.ext (by rfl) ?_
      apply heq_of_eq
      change (fun i : Fin n => (Fin.cons (widthPositive u) (Fin.snoc m (widthPositive v)) :
        Fin (n+2) → PositiveWidth) i.castSucc.succ) = m
      funext i
      rw [Fin.cons_succ,Fin.snoc_castSucc]

private def coreDecomp : CoreWithTails ≃ SingleRow ⊕ LongRows :=
  ⟨splitCore,joinCore,join_split,split_join⟩

private def coreDecompWeight : SingleRow ⊕ LongRows → ℕ := sumWeight singleWeight longWeight

private theorem many_width_sum (u v : Width) (n : ℕ) (m : Fin n → PositiveWidth) :
    (∑ i, ((manyRowCore u v n m).width i).val) = u.val + (∑ i, (m i).val) + v.val := by
  change (∑ i : Fin (n+2),
    ((Fin.cons (widthPositive u) (Fin.snoc m (widthPositive v)) : Fin (n+2) → PositiveWidth) i).val) = _
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc,Fin.snoc_last,widthPositive,Nat.add_assoc]

private theorem join_weight (a : SingleRow ⊕ LongRows) :
    (joinCore a).weight = coreDecompWeight a := by
  rcases a with ⟨w,b,t⟩ | ⟨⟨⟨u,b⟩,⟨v,t⟩⟩,⟨n,m⟩⟩
  · change tailHeight b + (∑ _ : Fin 1, w.val) + tailHeight t = _
    rw [Fin.sum_univ_one]
    rfl
  · change tailHeight (cast (congrArg RowTail (many_initial u v n m).symm) b) +
      (∑ i, ((manyRowCore u v n m).width i).val) +
      tailHeight (cast (congrArg RowTail (many_final u v n m).symm) t) = _
    have tail_cast {n m : ℕ} (e : n = m) (t : RowTail n) :
        tailHeight (cast (congrArg RowTail e) t) = tailHeight t := by subst m; rfl
    rw [many_width_sum,tail_cast (many_initial u v n m).symm b,tail_cast (many_final u v n m).symm t]
    dsimp [coreDecompWeight,sumWeight,longWeight,prodWeight,endWeight,tupleWeight,widthPositive]
    omega

private theorem join_long_iff (a : SingleRow ⊕ LongRows) :
    1 < (joinCore a).core.length ↔ a.isRight = true := by
  rcases a with ⟨w,b,t⟩ | ⟨⟨⟨u,b⟩,⟨v,t⟩⟩,⟨n,m⟩⟩
  · simp [joinCore,oneRowCore]
  · simp [joinCore,manyRowCore]

private def splitLong (a : CoreWithTails) (h : 1 < a.core.length) : LongRows :=
  (splitCore a).getRight ((join_long_iff _).mp (by rw [join_split]; exact h))

private theorem splitLong_spec (a : CoreWithTails) (h : 1 < a.core.length) :
    Sum.inr (splitLong a h) = splitCore a := Sum.inr_getRight _ _

private def longDecomp (n : ℕ) : WeightFiber longWeight n ≃ WeightedLongCore n where
  toFun a := ⟨joinCore (.inr a.val), (join_weight (.inr a.val)).trans a.property,
    (join_long_iff _).mpr rfl⟩
  invFun a := by
    refine ⟨splitLong a.val a.property.2, ?_⟩
    change coreDecompWeight (.inr (splitLong a.val a.property.2)) = n
    rw [splitLong_spec,← join_weight,join_split]
    exact a.property.1
  left_inv a := by
    apply Subtype.ext
    apply Sum.inr.inj (α := SingleRow)
    rw [splitLong_spec,split_join]
  right_inv a := by
    apply Subtype.ext
    change joinCore (.inr (splitLong a.val a.property.2)) = a.val
    rw [splitLong_spec,join_split]

private theorem coefficient_eq_shape_card (k : ℕ) :
    coeff (k+1) rowGenerating = (Nat.card (Eligible k) : ℚ) := by
  let n := k+1
  let : Finite (WeightFiber coreDecompWeight n) := finiteWeightSum _ _ n
  let e : WeightFiber coreDecompWeight n ≃ WeightedCore n := coreDecomp.symm.subtypeEquiv
     (p := fun a => coreDecompWeight a = n) (q := fun a => a.weight = n) (fun a => by
       change coreDecompWeight a = n ↔ (joinCore a).weight = n
       rw [join_weight])
  have : Finite (WeightedCore n) := Finite.of_equiv _ e
  have : Finite (WeightedLongCore n) := Finite.of_equiv _ (longDecomp n)
  have card := Nat.card_congr (rowShapeEquiv k)
  rw [Nat.card_sum,Nat.card_sum,Nat.card_unique,← Nat.card_congr e,← Nat.card_congr (longDecomp n)] at card
  have castCard := congrArg (fun x : ℕ => (x : ℚ)) card
  push_cast at castCard
  change coeff n rowGenerating = _
  rw [← castCard]
  have combined : rowGenerating = rowTail + weightSeries coreDecompWeight + weightSeries longWeight := by
    unfold coreDecompWeight
    rw [weightSeries_sum,weightSeries_single]
    have h := weightSeries_long
    unfold rowGenerating
    linear_combination -h
  rw [combined,map_add,map_add,← positive_series]
  simp only [weightSeries,coeff_mk]
  let : Unique (WeightFiber positiveWeight n) :=
    ⟨⟨⟨⟨n,Nat.succ_pos k⟩,rfl⟩⟩, fun a => Subtype.ext (Subtype.ext a.property)⟩
  rw [Nat.card_unique,Nat.cast_one,add_assoc]

theorem identity_fixed_count (k : ℕ) :
    2 * (fixedCount k (DihedralGroup.r 0) : ℤ) = identityTwice k := by
  have e : ↥(MulAction.fixedBy (Eligible k) (DihedralGroup.r 0 : DihedralGroup 4)) ≃ Eligible k :=
    Equiv.subtypeUnivEquiv (fun a => by
      change (DihedralGroup.r 0 : DihedralGroup 4) • a = a
      rw [DihedralGroup.r_zero,one_smul])
  have size : fixedCount k (DihedralGroup.r 0) = Nat.card (Eligible k) := Nat.card_congr e
  have hs := row_generating_coeff k
  rw [coefficient_eq_shape_card,← size] at hs
  exact_mod_cast hs

end PolyominoCount
