import Target
import P6A14.Lemmas

open PowerSeries

theorem wishpool_solution : wishpool_target_prop := by
  intro d
  rw [coeff_source_eq_sum]
  have hp : ∑ p ∈ (Finset.range (d + 1)).product (Finset.range (d + 1)), coeff d (tripodSourceSummand 2 1 2 1 1 1 p) =
      ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1), coeff d (tripodSourceSummand 2 1 2 1 1 1 (m, n)) := by
    exact Finset.sum_product _ _ _
  rw [hp]
  exact (parity_count_eq d).symm


