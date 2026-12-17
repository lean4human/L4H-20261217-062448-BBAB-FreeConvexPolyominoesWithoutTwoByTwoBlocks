import Target
import Mathlib.Tactic

namespace PolyominoCount

private theorem int_interval (P : ℤ → Prop)
    (step : ∀ a b, P a → P b → a < b → P (a + 1))
    {a b x : ℤ} (ha : P a) (hb : P b) (hax : a ≤ x) (hxb : x ≤ b) : P x := by
  have sweep (d : ℕ) (hd : a + (d : ℤ) ≤ b) : P (a + d) := by
    induction d with
    | zero => simpa using ha
    | succ d ih =>
      have prev : a + (d : ℤ) ≤ b := by omega
      simpa [Int.natCast_succ, add_assoc] using
        step (a + d) b (ih prev) hb (by omega)
  have hdiff : a + ((x - a).toNat : ℤ) = x := by omega
  have bound : a + ((x - a).toNat : ℤ) ≤ b := by rw [hdiff]; exact hxb
  simpa only [hdiff] using sweep (x - a).toNat bound

theorem row_interval {s : Shape37} (hs : tree37 s) {y a b x : ℤ}
    (ha : (a, y) ∈ s) (hb : (b, y) ∈ s) (hax : a ≤ x) (hxb : x ≤ b) :
    (x, y) ∈ s :=
  int_interval (fun t => (t, y) ∈ s)
    (fun a b ha hb hab => hs.2.1 (a,y) ha (b,y) hb rfl hab) ha hb hax hxb

theorem col_interval {s : Shape37} (hs : tree37 s) {x a b y : ℤ}
    (ha : (x, a) ∈ s) (hb : (x, b) ∈ s) (hay : a ≤ y) (hyb : y ≤ b) :
    (x, y) ∈ s :=
  int_interval (fun t => (x, t) ∈ s)
    (fun a b ha hb hab => hs.1 (x,a) ha (x,b) hb rfl hab) ha hb hay hyb

theorem row_intersection_unique {s : Shape37} (hs : tree37 s) {a b y z : ℤ}
    (hyz : y < z) (hay : (a,y) ∈ s) (haz : (a,z) ∈ s)
    (hby : (b,y) ∈ s) (hbz : (b,z) ∈ s) : a = b := by
  have no_two {x w : ℤ} (hxw : x < w) (hxy : (x,y) ∈ s) (hxz : (x,z) ∈ s)
      (hwy : (w,y) ∈ s) (hwz : (w,z) ∈ s) : False := by
    have hxy' := col_interval hs hxy hxz (show y ≤ y + 1 by omega) (show y + 1 ≤ z by omega)
    have hwy' := col_interval hs hwy hwz (show y ≤ y + 1 by omega) (show y + 1 ≤ z by omega)
    have hx := row_interval hs hxy hwy (show x ≤ x + 1 by omega) (show x + 1 ≤ w by omega)
    have hx' := row_interval hs hxy' hwy' (show x ≤ x + 1 by omega) (show x + 1 ≤ w by omega)
    exact hs.2.2 (x,y) hxy hx hxy' hx'
  rcases lt_trichotomy a b with h | h | h
  · exact (no_two h hay haz hby hbz).elim
  · exact h
  · exact (no_two h hby hbz hay haz).elim

theorem col_intersection_unique {s : Shape37} (hs : tree37 s) {a b x w : ℤ}
    (hxw : x < w) (hxa : (x,a) ∈ s) (hwa : (w,a) ∈ s)
    (hxb : (x,b) ∈ s) (hwb : (w,b) ∈ s) : a = b := by
  have no_two {y z : ℤ} (hyz : y < z) (hxy : (x,y) ∈ s) (hwy : (w,y) ∈ s)
      (hxz : (x,z) ∈ s) (hwz : (w,z) ∈ s) : False := by
    have hxy' := row_interval hs hxy hwy (show x ≤ x + 1 by omega) (show x + 1 ≤ w by omega)
    have hxz' := row_interval hs hxz hwz (show x ≤ x + 1 by omega) (show x + 1 ≤ w by omega)
    have hy := col_interval hs hxy hxz (show y ≤ y + 1 by omega) (show y + 1 ≤ z by omega)
    have hy' := col_interval hs hxy' hxz' (show y ≤ y + 1 by omega) (show y + 1 ≤ z by omega)
    exact hs.2.2 (x,y) hxy hxy' hy hy'
  rcases lt_trichotomy a b with h | h | h
  · exact (no_two h hxa hwa hxb hwb).elim
  · exact h
  · exact (no_two h hxb hwb hxa hwa).elim

end PolyominoCount
