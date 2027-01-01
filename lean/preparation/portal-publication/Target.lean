import Mathlib

open scoped BigOperators PowerSeries.WithPiTopology

noncomputable def tripodSourceInverse (sign : ℤ) (exponent : ℕ) : PowerSeries ℤ :=
  PowerSeries.invOfUnit (1 - PowerSeries.C sign * PowerSeries.X ^ exponent) 1

noncomputable def tripodSourceSummand (base leftWeight rightWeight : ℕ) (a b c : ℤ)
    (p : ℕ × ℕ) : PowerSeries ℤ :=
  (PowerSeries.X : PowerSeries ℤ) ^ (leftWeight * p.1 + rightWeight * p.2) *
    (∏ j ∈ Finset.range p.1, tripodSourceInverse a (base * (j + 1))) *
    (∏ j ∈ Finset.range p.2, tripodSourceInverse b (base * (j + 1))) *
    (∏' j : ℕ, tripodSourceInverse c (base * (p.1 + p.2 + j) + 1))

noncomputable def tripodSourceSeries (base leftWeight rightWeight : ℕ) (a b c : ℤ) :
    PowerSeries ℤ :=
  ∑' p : ℕ × ℕ, tripodSourceSummand base leftWeight rightWeight a b c p

noncomputable def tripodParityCount (leftWeight degree : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (degree + 1), ∑ n ∈ Finset.range (degree + 1),
    ∑ leftSize ∈ Finset.range (degree + 1), ∑ rightSize ∈ Finset.range (degree + 1),
      let used := leftWeight * m + 2 * n + leftSize + rightSize
      if used ≤ degree then
        (Nat.Partition.restricted leftSize fun part => part % 2 = 0 ∧ part ≤ 2 * m).card *
        (Nat.Partition.restricted rightSize fun part => part % 2 = 0 ∧ part ≤ 2 * n).card *
        (Nat.Partition.restricted (degree - used) fun part => part % 2 = 1 ∧ 2 * (m+n) < part).card
      else 0

def wishpool_target_prop : Prop :=
  ∀ degree : ℕ,
    (tripodSourceSeries 2 1 2 1 1 1).coeff degree = (tripodParityCount 1 degree : ℤ)
