import BurnsideArithmetic
import Mathlib.RingTheory.PowerSeries.WellKnown

namespace PolyominoCount

open PowerSeries

private abbrev Series := PowerSeries ℚ

noncomputable def rowVariable : Series := PowerSeries.X
noncomputable def geometric (q : ℚ) : Series := PowerSeries.mk (fun n => q^n)

private theorem geom_inverse (q : ℚ) :
    (1 - PowerSeries.C q * rowVariable) * geometric q = 1 := by
  ext n
  cases n with
  | zero =>
    simp [rowVariable,geometric,coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    have h : (1 - PowerSeries.C q * rowVariable) * geometric q =
        geometric q - PowerSeries.C q * (PowerSeries.X * geometric q) := by
      simp only [rowVariable,sub_mul,one_mul,mul_assoc]
    rw [h]
    simp only [map_sub,geometric,coeff_mk,coeff_C_mul,coeff_succ_X_mul,coeff_one,
      Nat.succ_ne_zero,ite_false]
    rw [pow_succ]
    ring

noncomputable def rowTail : Series := rowVariable * geometric 1

noncomputable def rowWidths : Series := rowVariable^2 * geometric 1

noncomputable def rowMarked : Series := rowVariable * (geometric 1)^2 - rowVariable

noncomputable def rowMarkedTwice : Series :=
  rowVariable * (1+rowVariable) * (geometric 1)^3 - rowVariable

noncomputable def rowGenerating : Series :=
  rowTail + rowWidths + 2*rowTail*rowMarked + rowTail^2*rowMarkedTwice +
    (rowWidths + rowTail*rowMarked)^2 * (1+geometric 2)

private theorem row_algebra {R : Type*} [CommRing R] (x g h : R)
    (hx : (1-x)*g = 1) (hy : (1-2*x)*h = 1) :
    let t := x*g
    let w := x^2*g
    let m := x*g^2-x
    let d := x*(1+x)*g^3-x
    2*(t+w+2*t*m+t^2*d+(w+t*m)^2*(1+h)) =
      8*(h-1) - (g*(6*t^3+4*t^2+10*t+4)-4) := by
  dsimp only
  let t := x*g
  let w := x^2*g
  let m := x*g^2-x
  let d := x*(1+x)*g^3-x
  change 2*(t+w+2*t*m+t^2*d+(w+t*m)^2*(1+h)) =
      8*(h-1) - (g*(6*t^3+4*t^2+10*t+4)-4)
  have hg : g = 1+t := by dsimp [t]; linear_combination hx
  have hm : (1-t)*h = g := by
    have h' : (1-t) = (1-2*x)*g := by dsimp [t]; linear_combination -hx
    rw [h']
    calc
      (1-2*x)*g*h = g*((1-2*x)*h) := by ring
      _ = g := by rw [hy,mul_one]
  have wt : w = x*t := by dsimp [w,t]; ring
  have mt : m = t*g-x := by dsimp [m,t]; ring
  have dt : d = t*g^2+t^2*g-x := by dsimp [d,t]; ring
  have ed : w+t*m = t^2*g := by rw [wt,mt]; ring
  have es : t+w+2*t*m+t^2*d = t-t^2+2*t^2*g+t^3*g^2+t^4*g := by
    rw [wt,mt,dt]
    linear_combination x*t*hg
  rw [ed,es,hg] at *
  linear_combination -2*(t^5+3*t^4+4*t^3+4*t^2+4*t+4)*hm

theorem row_generating_closed :
    2*rowGenerating =
      8*(geometric 2-1) -
        (geometric 1*(6*rowTail^3+4*rowTail^2+10*rowTail+4)-4) := by
  unfold rowGenerating rowWidths rowMarked rowMarkedTwice rowTail
  have h1 := geom_inverse 1
  have h2 := geom_inverse 2
  have e : PowerSeries.C (2 : ℚ) = (2 : Series) := by exact map_ofNat _ _
  rw [e] at h2
  simpa using row_algebra rowVariable (geometric 1) (geometric 2) (by simpa using h1)
    (by simpa using h2)

theorem geom_power (n : ℕ) :
    (geometric 1)^n = (invOneSubPow ℚ n).val := by
  have h1 : geometric 1 = (invOneSubPow ℚ 1).val := by
    ext d
    rw [show (1 : ℕ) = 0+1 from rfl,invOneSubPow_val_succ_eq_mk_add_choose]
    simp [geometric]
  induction n with
  | zero => simp [invOneSubPow_zero]
  | succ n ih =>
    rw [pow_succ,ih,h1,invOneSubPow_add,Units.val_mul]

private theorem binomial_row_coeff (n d : ℕ) :
    coeff n (geometric 1 * rowTail^d) = (n.choose d : ℚ) := by
  have form : geometric 1 * rowTail^d =
      rowVariable^d * (invOneSubPow ℚ (d+1)).val := by
    rw [← geom_power]
    unfold rowTail
    ring
  rw [form]
  have hc := (invOneSubPow_val_succ_eq_mk_add_choose (S := ℚ) (d := d))
  by_cases h : d ≤ n
  · have hn : n-d+d = n := Nat.sub_add_cancel h
    change coeff n (PowerSeries.X^d * (invOneSubPow ℚ (d+1)).val) = _
    rw [← hn,coeff_X_pow_mul,hc,coeff_mk]
    rw [Nat.add_comm d (n-d),hn]
  · have lt : n < d := lt_of_not_ge h
    change coeff n (PowerSeries.X^d * (invOneSubPow ℚ (d+1)).val) = _
    rw [coeff_X_pow_mul',ite_eq_right h,Nat.choose_eq_zero_of_lt lt,Nat.cast_zero]

private theorem choose_cubic (n : ℕ) :
    6*(n.choose 3 : ℚ)+4*(n.choose 2 : ℚ)+10*(n.choose 1 : ℚ)+4 =
      (n : ℚ)^3-(n : ℚ)^2+10*n+4 := by
  by_cases h : 2 ≤ n
  · have h2 := congrArg (fun a : ℕ => (a : ℚ)) (Nat.choose_succ_right_eq n 1)
    have h3 := congrArg (fun a : ℕ => (a : ℚ)) (Nat.choose_succ_right_eq n 2)
    have h1 : 1 ≤ n := by omega
    simp only [Nat.cast_mul,Nat.cast_sub h,Nat.cast_sub h1,Nat.choose_one_right,
      Nat.cast_ofNat] at h2 h3 ⊢
    linear_combination (n : ℚ)*h2 + 2*h3
  · have hn : n ≤ 1 := by omega
    interval_cases n <;> norm_num [Nat.choose]

theorem row_generating_coeff (k : ℕ) :
    2 * coeff (k+1) rowGenerating = (identityTwice k : ℚ) := by
  have main := congrArg (coeff (R := ℚ) (k+1)) row_generating_closed
  have e : geometric 1*(6*rowTail^3+4*rowTail^2+10*rowTail+4) =
      6*(geometric 1*rowTail^3)+4*(geometric 1*rowTail^2)+
        10*(geometric 1*rowTail^1)+4*(geometric 1*rowTail^0) := by ring
  rw [e] at main
  simp only [map_add,map_sub,coeff_ofNat_mul,binomial_row_coeff] at main
  have const : coeff (k+1) (4 : Series) = 0 := by
    rw [← show PowerSeries.C (4 : ℚ) = (4 : Series) from map_ofNat _ _,coeff_C]
    simp
  simp [geometric,coeff_one,const] at main
  have polynomial := choose_cubic (k+1)
  simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one] at polynomial
  have power : (2 : ℚ)^(k+4) = 8*2^(k+1) := by
    rw [show k+4 = (k+1)+3 by omega,pow_add]
    ring
  simp only [identityTwice,Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,
    Int.cast_ofNat,Int.cast_natCast]
  rw [power]
  linear_combination main - polynomial

end PolyominoCount
