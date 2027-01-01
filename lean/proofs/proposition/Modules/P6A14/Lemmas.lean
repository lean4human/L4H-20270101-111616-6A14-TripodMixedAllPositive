import Target
import Mathlib

open PowerSeries
open scoped BigOperators PowerSeries.WithPiTopology

noncomputable def geom (sign : ℤ) (step : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun t => if step ∣ t then sign ^ (t / step) else 0

lemma geom_coeff (sign : ℤ) (step t : ℕ) :
    coeff t (geom sign step) = if step ∣ t then sign ^ (t / step) else 0 := by
  simp [geom]

lemma src_eq_geom (sign : ℤ) (step : ℕ) (hstep : 0 < step) :
    tripodSourceInverse sign step = geom sign step := by
  have hconst : constantCoeff (1 - C sign * (X : PowerSeries ℤ) ^ step) = 1 := by
    rw [map_sub, map_one, map_mul, constantCoeff_C]
    have : constantCoeff ((X : PowerSeries ℤ) ^ step) = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_X_pow]
      simp [Ne.symm hstep.ne']
    rw [this, mul_zero, sub_zero]
  have hinv := invOfUnit_mul (1 - C sign * (X : PowerSeries ℤ) ^ step) 1 hconst
  have hgeo : geom sign step * (1 - C sign * (X : PowerSeries ℤ) ^ step) = 1 := by
    ext t
    rw [mul_sub, mul_one, map_sub]
    by_cases ht : t < step
    · have hzero : coeff t (geom sign step * (C sign * (X : PowerSeries ℤ) ^ step)) = 0 := by
        rw [mul_comm, mul_right_comm, mul_assoc, coeff_C_mul]
        rw [show geom sign step * (X : PowerSeries ℤ) ^ step = (X : PowerSeries ℤ) ^ step * geom sign step by ring, coeff_X_pow_mul']
        simp [not_le.mpr ht]
      rw [hzero, sub_zero, geom_coeff]
      by_cases ht0 : t = 0
      · subst ht0
        simp [coeff_one]
      · have : ¬ step ∣ t := by
          intro h
          exact (Nat.not_le_of_gt ht) (Nat.le_of_dvd (Nat.pos_of_ne_zero ht0) h)
        simp [this, coeff_one, ht0]
    · have hle : step ≤ t := Nat.le_of_not_gt ht
      have hmul : coeff t (geom sign step * (C sign * (X : PowerSeries ℤ) ^ step)) =
          sign * coeff (t - step) (geom sign step) := by
        rw [mul_comm, mul_right_comm, mul_assoc, coeff_C_mul]
        rw [show geom sign step * (X : PowerSeries ℤ) ^ step = (X : PowerSeries ℤ) ^ step * geom sign step by ring, coeff_X_pow_mul', ite_eq_left hle]
      rw [hmul, geom_coeff, geom_coeff]
      by_cases hd : step ∣ t
      · have hd' : step ∣ (t - step) := Nat.dvd_sub hd (dvd_refl step)
        rw [ite_eq_left hd, ite_eq_left hd']
        have hdiv : (t - step) / step = t / step - 1 := by
          have h0 := Nat.div_eq_sub_div hstep hle
          apply Nat.eq_sub_of_add_eq
          omega
        rw [hdiv]
        have hpos : 1 ≤ t / step := (Nat.one_le_div_iff hstep).mpr hle
        have hpow : sign * sign ^ (t / step - 1) = sign ^ (t / step) := by
          rw [← pow_succ']
          congr 1
          omega
        rw [hpow]
        simp [coeff_one, Nat.ne_of_gt (lt_of_lt_of_le hstep hle)]
      · have hnd : ¬ step ∣ (t - step) := by
          intro h
          apply hd
          have := Nat.dvd_add h (dvd_refl step)
          rwa [Nat.sub_add_cancel hle] at this
        rw [ite_eq_right hd, ite_eq_right hnd]
        simp [coeff_one, Nat.ne_of_gt (lt_of_lt_of_le hstep hle)]
  have h1 : tripodSourceInverse sign step * (1 - C sign * (X : PowerSeries ℤ) ^ step) = 1 := hinv
  calc
    tripodSourceInverse sign step = tripodSourceInverse sign step * 1 := by rw [mul_one]
    _ = tripodSourceInverse sign step * (geom sign step * (1 - C sign * (X : PowerSeries ℤ) ^ step)) := by rw [hgeo]
    _ = (tripodSourceInverse sign step * (1 - C sign * (X : PowerSeries ℤ) ^ step)) * geom sign step := by ring
    _ = geom sign step := by rw [h1, one_mul]


lemma geom_series (step : ℕ) (hstep : 0 < step) :
    (∑' j : ℕ, (X : PowerSeries ℤ) ^ (step * j)) = geom 1 step := by
  letI := WithPiTopology.instTopologicalSpace ℤ
  have hpow : (fun j : ℕ => (X : PowerSeries ℤ) ^ (step * j)) =
      (fun j : ℕ => ((X : PowerSeries ℤ) ^ step) ^ j) := by
    funext j
    rw [← pow_mul]
  rw [hpow]
  have hc : constantCoeff ((X : PowerSeries ℤ) ^ step) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_X_pow]
    simp [Ne.symm hstep.ne']
  have hmul := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (f := (X : PowerSeries ℤ) ^ step) hc
  have hgeo : geom 1 step * (1 - (X : PowerSeries ℤ) ^ step) = 1 := by
    have hconst : constantCoeff (1 - C (1 : ℤ) * (X : PowerSeries ℤ) ^ step) = 1 := by
      rw [map_sub, map_one, map_mul, constantCoeff_C, hc, mul_zero, sub_zero]
    have hinv := invOfUnit_mul (1 - C (1 : ℤ) * (X : PowerSeries ℤ) ^ step) 1 hconst
    have heq : tripodSourceInverse 1 step = geom 1 step := src_eq_geom 1 step hstep
    have : geom 1 step * (1 - C (1 : ℤ) * (X : PowerSeries ℤ) ^ step) = 1 := by
      rw [← heq]
      exact hinv
    simpa using this
  have hunit : (1 - (X : PowerSeries ℤ) ^ step) * geom 1 step = 1 := by
    rw [mul_comm, hgeo]
  calc
    (∑' j : ℕ, ((X : PowerSeries ℤ) ^ step) ^ j)
        = (∑' j : ℕ, ((X : PowerSeries ℤ) ^ step) ^ j) * 1 := by rw [mul_one]
    _ = (∑' j : ℕ, ((X : PowerSeries ℤ) ^ step) ^ j) * ((1 - (X : PowerSeries ℤ) ^ step) * geom 1 step) := by rw [hunit]
    _ = ((∑' j : ℕ, ((X : PowerSeries ℤ) ^ step) ^ j) * (1 - (X : PowerSeries ℤ) ^ step)) * geom 1 step := by ring
    _ = geom 1 step := by rw [hmul, one_mul]

noncomputable def partGF (p : ℕ → Prop) [DecidablePred p] : PowerSeries ℤ :=
  PowerSeries.mk fun n => ((Nat.Partition.restricted n p).card : ℤ)

lemma partGF_eq_tprod (p : ℕ → Prop) [DecidablePred p] :
    partGF p = ∏' i, if p (i + 1) then ∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * j) else 1 := by
  letI := WithPiTopology.instTopologicalSpace ℤ
  unfold partGF
  exact Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℤ p

lemma partGF_coeff (p : ℕ → Prop) [DecidablePred p] (n : ℕ) :
    coeff n (partGF p) = ((Nat.Partition.restricted n p).card : ℤ) := by
  simp [partGF]

lemma even_side_eq (m : ℕ) :
    (∏ j ∈ Finset.range m, geom 1 (2 * (j + 1))) =
      partGF (fun k => k % 2 = 0 ∧ k ≤ 2 * m) := by
  letI := WithPiTopology.instTopologicalSpace ℤ
  rw [partGF_eq_tprod]
  let f : ℕ → PowerSeries ℤ := fun i =>
    if (i + 1) % 2 = 0 ∧ i + 1 ≤ 2 * m then
      ∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * j) else 1
  change _ = ∏' i, f i
  have hsupp : ∀ i ∉ Finset.range (2 * m), f i = 1 := by
    intro i hi
    have : ¬ i + 1 ≤ 2 * m := by
      intro h
      apply hi
      exact Finset.mem_range.mpr (by omega)
    have hnot : ¬ ((i + 1) % 2 = 0 ∧ i + 1 ≤ 2 * m) := by
      intro h
      exact this h.2
    dsimp [f]
    rw [ite_eq_right hnot]
  rw [tprod_eq_prod hsupp]
  have hseries : ∀ j < m, f (2 * j + 1) = geom 1 (2 * (j + 1)) := by
    intro j hj
    have hcond : (2 * j + 1 + 1) % 2 = 0 ∧ 2 * j + 1 + 1 ≤ 2 * m := by
      constructor <;> omega
    dsimp [f]
    rw [ite_eq_left hcond]
    have hgs := geom_series (2 * (j + 1)) (by omega)
    rw [← hgs]
    apply tsum_congr
    intro t
    congr 1
  have hfilter : (∏ i ∈ Finset.range (2 * m), f i) =
      ∏ i ∈ (Finset.range (2 * m)).filter (fun i => (i + 1) % 2 = 0), f i := by
    refine (Finset.prod_filter_of_ne ?_).symm
    intro i hi hne
    by_contra h
    apply hne
    dsimp [f]
    have hnot : ¬ ((i + 1) % 2 = 0 ∧ i + 1 ≤ 2 * m) := by
      intro hc
      exact h hc.1
    rw [ite_eq_right hnot]
  have hodd : (∏ i ∈ (Finset.range (2 * m)).filter (fun i => (i + 1) % 2 = 0), f i) =
      ∏ j ∈ Finset.range m, f (2 * j + 1) := by
    refine (Finset.prod_bij (fun j _ => 2 * j + 1) ?_ ?_ ?_ ?_).symm
    · intro j hj
      have hj' : j < m := Finset.mem_range.mp hj
      apply Finset.mem_filter.mpr
      constructor
      · exact Finset.mem_range.mpr (by omega)
      · omega
    · intro j1 hj1 j2 hj2 h
      omega
    · intro i hi
      have hi' := Finset.mem_filter.mp hi
      have hlt : i < 2 * m := Finset.mem_range.mp hi'.1
      have he : (i + 1) % 2 = 0 := hi'.2
      refine ⟨i / 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro j hj
      rfl
  rw [hfilter, hodd]
  apply Finset.prod_congr rfl
  intro j hj
  exact (hseries j (Finset.mem_range.mp hj)).symm

lemma coeff_X_pow_zero_of_lt (k d : ℕ) (g : PowerSeries ℤ) (h : d < k) :
    coeff d ((X : PowerSeries ℤ) ^ k * g) = 0 := by
  rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr h)]

lemma outside_range (d : ℕ) (p : ℕ × ℕ)
    (hp : p ∉ (Finset.range (d + 1)).product (Finset.range (d + 1))) :
    d + 1 ≤ p.1 ∨ d + 1 ≤ p.2 := by
  by_cases h1 : p.1 < d + 1
  · by_cases h2 : p.2 < d + 1
    · exact (hp (Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩)).elim
    · exact Or.inr (le_of_not_gt h2)
  · exact Or.inl (le_of_not_gt h1)

lemma summand_coeff_zero_of_large (d : ℕ) (p : ℕ × ℕ)
    (hp : p ∉ (Finset.range (d + 1)).product (Finset.range (d + 1))) :
    coeff d (tripodSourceSummand 2 1 2 1 1 1 p) = 0 := by
  have hlarge : d < p.1 + 2 * p.2 := by
    rcases outside_range d p hp with hm | hn
    · omega
    · omega
  unfold tripodSourceSummand
  simpa [mul_assoc] using coeff_X_pow_zero_of_lt (p.1 + 2 * p.2) d _ hlarge

lemma coeff_source_eq_sum (d : ℕ) :
    coeff d (tripodSourceSeries 2 1 2 1 1 1) =
      ∑ p ∈ (Finset.range (d + 1)).product (Finset.range (d + 1)),
        coeff d (tripodSourceSummand 2 1 2 1 1 1 p) := by
  letI := WithPiTopology.instTopologicalSpace ℤ
  have hs : Summable (tripodSourceSummand 2 1 2 1 1 1) := by
    rw [WithPiTopology.summable_iff_summable_coeff]
    intro t
    refine summable_of_hasFiniteSupport ?_
    refine ((Finset.range (t + 1)).product (Finset.range (t + 1))).finite_toSet.subset ?_
    intro p hp
    by_contra hout
    exact hp (summand_coeff_zero_of_large t p hout)
  have hcoeff := (WithPiTopology.hasSum_iff_hasSum_coeff (R := ℤ)).mp hs.hasSum d
  unfold tripodSourceSeries
  rw [← hcoeff.tsum_eq]
  exact tsum_eq_sum fun p hp => summand_coeff_zero_of_large d p hp

lemma prod_inv_eq_prod_geom (m : ℕ) :
    (∏ j ∈ Finset.range m, tripodSourceInverse 1 (2 * (j + 1))) =
      ∏ j ∈ Finset.range m, geom 1 (2 * (j + 1)) := by
  apply Finset.prod_congr rfl
  intro j hj
  exact src_eq_geom 1 _ (by omega)

lemma tprod_inv_eq_tprod_geom (offset : ℕ) :
    (∏' j : ℕ, tripodSourceInverse 1 (2 * (offset + j) + 1)) =
      ∏' j : ℕ, geom 1 (2 * (offset + j) + 1) := by
  letI := WithPiTopology.instTopologicalSpace ℤ
  apply tprod_congr
  intro j
  exact src_eq_geom 1 _ (by omega)

lemma tower_eq (offset : ℕ) :
    (∏' j : ℕ, geom 1 (2 * (offset + j) + 1)) =
      partGF (fun k => k % 2 = 1 ∧ 2 * offset < k) := by
  letI := WithPiTopology.instTopologicalSpace ℤ
  rw [partGF_eq_tprod]
  let f : ℕ → PowerSeries ℤ := fun i =>
    if (i + 1) % 2 = 1 ∧ 2 * offset < i + 1 then
      ∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * j) else 1
  change _ = ∏' i, f i
  -- both products equal the product over j of the corresponding factor
  have hleft : (∏' j : ℕ, geom 1 (2 * (offset + j) + 1)) =
      ∏' j : ℕ, f (2 * (offset + j)) := by
    apply tprod_congr
    intro j
    have hcond : (2 * (offset + j) + 1) % 2 = 1 ∧ 2 * offset < 2 * (offset + j) + 1 := by
      constructor <;> omega
    dsimp [f]
    rw [ite_eq_left hcond]
    have hgs := geom_series (2 * (offset + j) + 1) (by omega)
    rw [← hgs]
  have hsupp : ∀ i, f i ≠ 1 → ∃ j, i = 2 * (offset + j) := by
    intro i hi
    by_cases hcond : (i + 1) % 2 = 1 ∧ 2 * offset < i + 1
    · have hodd : (i + 1) % 2 = 1 := hcond.1
      have hgt : 2 * offset < i + 1 := hcond.2
      have hi_even : i % 2 = 0 := by omega
      have hge : 2 * offset ≤ i := by omega
      refine ⟨i / 2 - offset, ?_⟩
      omega
    · exfalso
      apply hi
      dsimp [f]
      rw [ite_eq_right hcond]
  rw [hleft]
  symm
  refine tprod_eq_tprod_of_ne_one_bij (fun x => 2 * (offset + x.1)) ?_ ?_ ?_
  · intro x y h
    apply Subtype.ext
    have : 2 * (offset + x.1) = 2 * (offset + y.1) := h
    omega
  · intro i hi
    have hne : f i ≠ 1 := hi
    obtain ⟨j, hj⟩ := hsupp i hne
    refine ⟨⟨j, ?_⟩, hj.symm⟩
    -- membership in mulSupport of composed function
    change f (2 * (offset + j)) ≠ 1
    simpa [hj] using hne
  · intro x
    rfl

lemma summand_eq (m n : ℕ) :
    tripodSourceSummand 2 1 2 1 1 1 (m, n) =
      (X : PowerSeries ℤ) ^ (m + 2 * n) *
        partGF (fun k => k % 2 = 0 ∧ k ≤ 2 * m) *
        partGF (fun k => k % 2 = 0 ∧ k ≤ 2 * n) *
        partGF (fun k => k % 2 = 1 ∧ 2 * (m + n) < k) := by
  unfold tripodSourceSummand
  rw [prod_inv_eq_prod_geom, prod_inv_eq_prod_geom, tprod_inv_eq_tprod_geom]
  rw [even_side_eq m, even_side_eq n, tower_eq (m + n)]
  simp [one_mul]

lemma coeff_mul_range (f g : PowerSeries ℤ) (d : ℕ) :
    coeff d (f * g) = ∑ i ∈ Finset.range (d + 1), coeff i f * coeff (d - i) g := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]



lemma coeff_triple (A B C : PowerSeries ℤ) (d : ℕ) :
    coeff d (A * B * C) =
      ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
        if i + j ≤ d then coeff i A * coeff j B * coeff (d - (i + j)) C else 0 := by
  rw [coeff_mul_range]
  have hAB : ∀ u, coeff u (A * B) =
      ∑ i ∈ Finset.range (u + 1), coeff i A * coeff (u - i) B := fun u => coeff_mul_range A B u
  simp_rw [hAB, Finset.sum_mul]
  -- sum_{u≤d} sum_{i≤u} ...
  let term : ℕ → ℕ → ℤ := fun i j => coeff i A * coeff j B * coeff (d - (i + j)) C
  have hleft :
      ∑ u ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (u + 1),
        (coeff i A * coeff (u - i) B) * coeff (d - u) C =
      ∑ u ∈ Finset.range (d + 1), ∑ i ∈ Finset.range (d + 1),
        if i ≤ u then term i (u - i) else 0 := by
    apply Finset.sum_congr rfl
    intro u hu
    have hu' : u ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
    rw [← Finset.sum_filter]
    have hset : (Finset.range (d + 1)).filter (fun i => i ≤ u) = Finset.range (u + 1) := by
      ext i
      simp [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hset]
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp [term]
    have : u - i + i = u := Nat.sub_add_cancel hi'
    have hidx : d - (i + (u - i)) = d - u := by omega
    rw [hidx]
  rw [hleft, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  -- sum_u if i≤u then term i (u-i) = sum_j if i+j≤d then term i j
  let g : ℕ → ℤ := fun u => if i ≤ u then term i (u - i) else 0
  -- reindex u = i+j
  have hre : ∑ u ∈ Finset.range (d + 1), g u =
      ∑ j ∈ Finset.range (d + 1), if i + j ≤ d then term i j else 0 := by
    -- split range into u < i and u ≥ i
    have hzero : ∑ u ∈ Finset.range i, g u = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      have : u < i := Finset.mem_range.mp hu
      dsimp [g]
      rw [ite_eq_right (by omega)]
    by_cases hid : i ≤ d
    · have hsplit : ∑ u ∈ Finset.range (d + 1), g u =
          ∑ u ∈ Finset.range i, g u + ∑ k ∈ Finset.range (d + 1 - i), g (i + k) := by
        have hd : d + 1 = i + (d + 1 - i) := by omega
        conv_lhs => rw [hd]
        rw [Finset.sum_range_add]
      rw [hsplit, hzero, zero_add]
      have hlen : d + 1 - i = d - i + 1 := by omega
      rw [hlen]
      have hshift : ∑ k ∈ Finset.range (d - i + 1), g (i + k) =
          ∑ k ∈ Finset.range (d - i + 1), term i k := by
        apply Finset.sum_congr rfl
        intro k hk
        dsimp [g]
        rw [ite_eq_left (by omega)]
        congr 2
        omega
      rw [hshift]
      rw [← Finset.sum_filter]
      apply Finset.sum_congr
      · ext j
        simp [Finset.mem_filter, Finset.mem_range]
        omega
      · intro j hj
        have : i + j ≤ d := (Finset.mem_filter.mp hj).2
        rfl
    · have hi_gt : d < i := Nat.lt_of_not_ge hid
      have : ∑ u ∈ Finset.range (d + 1), g u = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        have : u ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
        dsimp [g]
        rw [ite_eq_right (by omega)]
      rw [this]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have : ¬ i + j ≤ d := by omega
      rw [ite_eq_right this]
  exact hre

lemma coeff_shift_product (w d : ℕ) (A B C : PowerSeries ℤ) :
    coeff d ((X : PowerSeries ℤ) ^ w * A * B * C) =
      if w ≤ d then
        ∑ i ∈ Finset.range (d - w + 1), ∑ j ∈ Finset.range (d - w + 1),
          if i + j ≤ d - w then coeff i A * coeff j B * coeff (d - w - (i + j)) C else 0
      else 0 := by
  have hassoc : (X : PowerSeries ℤ) ^ w * A * B * C = (X : PowerSeries ℤ) ^ w * (A * B * C) := by ring
  rw [hassoc, coeff_X_pow_mul']
  by_cases hw : w ≤ d
  · rw [ite_eq_left hw, ite_eq_left hw, coeff_triple]
  · rw [ite_eq_right hw, ite_eq_right hw]


noncomputable def convTerm (m n d i j : ℕ) : ℤ :=
  if i + j ≤ d - (m + 2 * n) then
    coeff i (partGF (fun k => k % 2 = 0 ∧ k ≤ 2 * m)) *
    coeff j (partGF (fun k => k % 2 = 0 ∧ k ≤ 2 * n)) *
    coeff (d - (m + 2 * n) - (i + j)) (partGF (fun k => k % 2 = 1 ∧ 2 * (m + n) < k))
  else 0

lemma summand_coeff_count (m n d : ℕ) :
    coeff d (tripodSourceSummand 2 1 2 1 1 1 (m, n)) =
      ∑ leftSize ∈ Finset.range (d + 1), ∑ rightSize ∈ Finset.range (d + 1),
        let used := m + 2 * n + leftSize + rightSize
        if used ≤ d then
          ((Nat.Partition.restricted leftSize fun part => part % 2 = 0 ∧ part ≤ 2 * m).card : ℤ) *
          ((Nat.Partition.restricted rightSize fun part => part % 2 = 0 ∧ part ≤ 2 * n).card : ℤ) *
          ((Nat.Partition.restricted (d - used) fun part => part % 2 = 1 ∧ 2 * (m + n) < part).card : ℤ)
        else 0 := by
  rw [summand_eq]
  rw [coeff_shift_product]
  by_cases hw : m + 2 * n ≤ d
  · rw [ite_eq_left hw]
    -- extend ranges from d-w+1 to d+1
    have hsub : d - (m + 2 * n) + 1 ≤ d + 1 := by omega
    have hext1 : ∑ i ∈ Finset.range (d - (m + 2 * n) + 1),
        ∑ j ∈ Finset.range (d - (m + 2 * n) + 1),
          convTerm m n d i j
        = ∑ i ∈ Finset.range (d + 1), ∑ j ∈ Finset.range (d + 1),
          convTerm m n d i j := by
      -- outer extension
      have houter : ∑ i ∈ Finset.range (d - (m + 2 * n) + 1),
          ∑ j ∈ Finset.range (d - (m + 2 * n) + 1),
            convTerm m n d i j
          = ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d - (m + 2 * n) + 1),
            convTerm m n d i j := by
        apply Finset.sum_subset
        · intro i hi
          exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hsub)
        · intro i hi hni
          apply Finset.sum_eq_zero
          intro j hj
          have : ¬ i + j ≤ d - (m + 2 * n) := by
            have : d - (m + 2 * n) < i := by
              have := Finset.mem_range.mp hi
              have : ¬ i < d - (m + 2 * n) + 1 := by
                intro h
                exact hni (Finset.mem_range.mpr h)
              omega
            omega
          unfold convTerm
          rw [ite_eq_right this]
      rw [houter]
      apply Finset.sum_congr rfl
      intro i hi
      apply Finset.sum_subset
      · intro j hj
        exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hsub)
      · intro j hj hnj
        have : ¬ i + j ≤ d - (m + 2 * n) := by
          have : d - (m + 2 * n) < j := by
            have : ¬ j < d - (m + 2 * n) + 1 := by
              intro h
              exact hnj (Finset.mem_range.mpr h)
            omega
          omega
        unfold convTerm
        rw [ite_eq_right this]
    simp [convTerm] at hext1
    rw [hext1]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hij : i + j ≤ d - (m + 2 * n)
    · rw [ite_eq_left hij]
      have hused : m + 2 * n + i + j ≤ d := by omega
      dsimp
      rw [ite_eq_left hused]
      rw [partGF_coeff, partGF_coeff, partGF_coeff]
      have hidx : d - (m + 2 * n) - (i + j) = d - (m + 2 * n + i + j) := by omega
      rw [hidx]
    · rw [ite_eq_right hij]
      have hused : ¬ m + 2 * n + i + j ≤ d := by omega
      dsimp
      rw [ite_eq_right hused]
  · rw [ite_eq_right hw]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have : ¬ m + 2 * n + i + j ≤ d := by omega
    dsimp
    rw [ite_eq_right this]

lemma parity_count_eq (d : ℕ) :
    (tripodParityCount 1 d : ℤ) =
      ∑ m ∈ Finset.range (d + 1), ∑ n ∈ Finset.range (d + 1),
        coeff d (tripodSourceSummand 2 1 2 1 1 1 (m, n)) := by
  unfold tripodParityCount
  simp_rw [summand_coeff_count]
  norm_cast
  apply Finset.sum_congr rfl
  intro m hm
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.one_mul]

