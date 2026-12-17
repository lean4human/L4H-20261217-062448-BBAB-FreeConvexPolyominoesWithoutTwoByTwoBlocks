import Target
import RowEnumeration
import QuarterTurnCount
import HalfTurnCount

open PolyominoCount

theorem wishpool_solution : wishpool_target_prop := by
  intro k
  exact counted_shapes_of_fixed_counts k (identity_fixed_count k) (quarter_fixed_count k)
    (half_fixed_count k) (axis_fixed_count k) (diagonal_fixed_count k)
