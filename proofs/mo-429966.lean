import OMAStatements.S_mo_429966
open OMA.S_mo_429966
open Filter
open scoped Topology

/-! Witness: the lacunary series `WF x = ∑ 8^-k sin (2π 64^k x)`, exponent `1/2`, in `ℝ¹`.
It satisfies `WF x = sin (2π x) + WF (64 x) / 8` and has period one. Along `y = x + 64^-k`
the `1/2`-quotient stays at most `8/7`; along `y = x ± 64^-k/4` it is at least `10/7`. -/

private lemma abs_sin_le (t : ℝ) : |Real.sin t| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_le]
    refine ⟨?_, Real.sin_le ht⟩
    rcases le_total t Real.pi with h | h
    · linarith [Real.sin_nonneg_of_nonneg_of_le_pi ht h]
    · linarith [Real.neg_one_le_sin t, Real.pi_gt_three]
  · have ht' : 0 ≤ -t := by linarith
    rw [abs_of_nonpos ht, abs_le]
    have h1 := Real.sin_le ht'
    rw [Real.sin_neg] at h1
    refine ⟨by linarith, ?_⟩
    rcases le_total (-t) Real.pi with h | h
    · have := Real.sin_nonneg_of_nonneg_of_le_pi ht' h
      rw [Real.sin_neg] at this
      linarith
    · linarith [Real.sin_le_one t, Real.pi_gt_three]

private lemma sin_lip (a b : ℝ) : |Real.sin a - Real.sin b| ≤ |a - b| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have h1 := abs_sin_le ((a - b) / 2)
  have h2 := Real.abs_cos_le_one ((a + b) / 2)
  rw [abs_div, abs_two] at h1
  have h3 : 0 ≤ |Real.sin ((a - b) / 2)| := abs_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left h2 h3]

private lemma dsin (x h : ℝ) :
    |Real.sin (2 * Real.pi * (x + h)) - Real.sin (2 * Real.pi * x)| ≤ 8 * |h| := by
  have := sin_lip (2 * Real.pi * (x + h)) (2 * Real.pi * x)
  rw [show 2 * Real.pi * (x + h) - 2 * Real.pi * x = (2 * Real.pi) * h by ring, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at this
  have hpi := Real.pi_le_four
  nlinarith [mul_nonneg (abs_nonneg h) (sub_nonneg.2 hpi)]

private noncomputable def tm (x : ℝ) (k : ℕ) : ℝ :=
  (1 / 8 : ℝ) ^ k * Real.sin (2 * Real.pi * ((64 : ℝ) ^ k * x))

private lemma tm_bound (x : ℝ) (k : ℕ) : |tm x k| ≤ (1 / 8 : ℝ) ^ k := by
  unfold tm
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 8 : ℝ) ^ k)]
  calc (1 / 8 : ℝ) ^ k * |Real.sin (2 * Real.pi * ((64 : ℝ) ^ k * x))| ≤ (1 / 8 : ℝ) ^ k * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (by positivity)
    _ = (1 / 8 : ℝ) ^ k := mul_one _

private lemma geo_summ : Summable (fun k : ℕ => (1 / 8 : ℝ) ^ k) :=
  summable_geometric_of_lt_one (by norm_num) (by norm_num)

private lemma tm_summ (x : ℝ) : Summable (tm x) :=
  summable_abs_iff.1 (Summable.of_nonneg_of_le (fun k => abs_nonneg _) (tm_bound x) geo_summ)

private noncomputable def WF (x : ℝ) : ℝ := ∑' k, tm x k

private lemma WF_abs (x : ℝ) : |WF x| ≤ 8 / 7 := by
  unfold WF
  have hs := tm_summ x
  have hsum : ∑' k : ℕ, (1 / 8 : ℝ) ^ k = 8 / 7 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [abs_le]
  constructor
  · have := Summable.tsum_le_tsum (fun k => (abs_le.1 (tm_bound x k)).1) geo_summ.neg hs
    rw [tsum_neg, hsum] at this
    linarith
  · have := Summable.tsum_le_tsum (fun k => (abs_le.1 (tm_bound x k)).2) hs geo_summ
    rw [hsum] at this
    linarith

private lemma WF_rec (x : ℝ) : WF x = Real.sin (2 * Real.pi * x) + 1 / 8 * WF (64 * x) := by
  unfold WF
  rw [(tm_summ x).tsum_eq_zero_add, ← tsum_mul_left]
  congr 1
  · simp [tm]
  · refine tsum_congr (fun k => ?_)
    unfold tm
    rw [show (64 : ℝ) ^ (k + 1) * x = (64 : ℝ) ^ k * (64 * x) by ring]
    ring

private lemma WF_add_nat (x : ℝ) (n : ℕ) : WF (x + n) = WF x := by
  unfold WF
  refine tsum_congr (fun k => ?_)
  unfold tm
  have e : 2 * Real.pi * ((64 : ℝ) ^ k * (x + n)) =
      2 * Real.pi * ((64 : ℝ) ^ k * x) + ((64 ^ k * n : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    ring
  rw [e, Real.sin_add_nat_mul_two_pi]

private lemma WF_diff (a b : ℝ) : |WF a - WF b| ≤ 16 / 7 := by
  have h1 := abs_le.1 (WF_abs a)
  have h2 := abs_le.1 (WF_abs b)
  rw [abs_le]
  constructor <;> linarith

/-! Scaling: `WF (x + 64^-k h) - WF x` is `8^-k (WF (64^k x + h) - WF (64^k x))` up to
`(8/7) |h| (8^-k - 64^-k)`. -/
private lemma keyB (k : ℕ) : ∀ x h : ℝ,
    |WF (x + (1 / 64 : ℝ) ^ k * h) - WF x
        - (1 / 8 : ℝ) ^ k * (WF ((64 : ℝ) ^ k * x + h) - WF ((64 : ℝ) ^ k * x))|
      ≤ 8 / 7 * |h| * ((1 / 8 : ℝ) ^ k - (1 / 64 : ℝ) ^ k) := by
  induction k with
  | zero =>
    intro x h
    simp
  | succ k ih =>
    intro x h
    have e1 := WF_rec (x + (1 / 64 : ℝ) ^ (k + 1) * h)
    have e2 := WF_rec x
    rw [show 64 * (x + (1 / 64 : ℝ) ^ (k + 1) * h) = 64 * x + (1 / 64 : ℝ) ^ k * h by ring]
      at e1
    rw [show (64 : ℝ) ^ (k + 1) * x = (64 : ℝ) ^ k * (64 * x) by ring]
    have hih := ih (64 * x) h
    have hs := dsin x ((1 / 64 : ℝ) ^ (k + 1) * h)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 64 : ℝ) ^ (k + 1))] at hs
    have key : WF (x + (1 / 64 : ℝ) ^ (k + 1) * h) - WF x
        - (1 / 8 : ℝ) ^ (k + 1) * (WF ((64 : ℝ) ^ k * (64 * x) + h) - WF ((64 : ℝ) ^ k * (64 * x)))
        = (Real.sin (2 * Real.pi * (x + (1 / 64 : ℝ) ^ (k + 1) * h)) - Real.sin (2 * Real.pi * x))
          + 1 / 8 * (WF (64 * x + (1 / 64 : ℝ) ^ k * h) - WF (64 * x)
            - (1 / 8 : ℝ) ^ k * (WF ((64 : ℝ) ^ k * (64 * x) + h)
              - WF ((64 : ℝ) ^ k * (64 * x)))) := by
      rw [e1, e2]
      ring
    rw [key]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
    have hfin := add_le_add hs (mul_le_mul_of_nonneg_left hih (by norm_num : (0 : ℝ) ≤ 1 / 8))
    refine le_trans hfin (le_of_eq ?_)
    ring

private lemma small (x : ℝ) (k : ℕ) :
    |WF (x + (1 / 64 : ℝ) ^ k) - WF x| ≤ 8 / 7 * (1 / 8 : ℝ) ^ k := by
  have h := keyB k x 1
  have hp := WF_add_nat ((64 : ℝ) ^ k * x) 1
  rw [Nat.cast_one] at hp
  simp only [hp, sub_self, mul_zero, sub_zero, mul_one, abs_one] at h
  have : 0 ≤ (1 / 64 : ℝ) ^ k := by positivity
  linarith

private lemma quarter (y : ℝ) : ∃ h : ℝ, |h| = 1 / 4 ∧ 1 ≤ |WF (y + h) - WF y| := by
  have ep : WF (y + 1 / 4) - WF y =
      Real.cos (2 * Real.pi * y) - Real.sin (2 * Real.pi * y) := by
    rw [WF_rec (y + 1 / 4), WF_rec y]
    have e1 : 64 * (y + 1 / 4) = 64 * y + ((16 : ℕ) : ℝ) := by
      push_cast
      ring
    rw [e1, WF_add_nat]
    have e2 : 2 * Real.pi * (y + 1 / 4) = 2 * Real.pi * y + Real.pi / 2 := by ring
    rw [e2, Real.sin_add_pi_div_two]
    ring
  have em : WF (y + -(1 / 4)) - WF y =
      -Real.cos (2 * Real.pi * y) - Real.sin (2 * Real.pi * y) := by
    rw [WF_rec (y + -(1 / 4)), WF_rec y]
    have e0 := WF_add_nat (64 * (y + -(1 / 4))) 16
    have e1 : 64 * (y + -(1 / 4)) + ((16 : ℕ) : ℝ) = 64 * y := by
      push_cast
      ring
    rw [e1] at e0
    rw [← e0]
    have e2 : 2 * Real.pi * (y + -(1 / 4)) = 2 * Real.pi * y - Real.pi / 2 := by ring
    rw [e2, Real.sin_sub_pi_div_two]
    ring
  by_cases hc : 1 ≤ |Real.cos (2 * Real.pi * y) - Real.sin (2 * Real.pi * y)|
  · exact ⟨1 / 4, by norm_num, by rw [ep]; exact hc⟩
  · refine ⟨-(1 / 4), by norm_num, ?_⟩
    rw [em]
    push_neg at hc
    by_contra hd
    push_neg at hd
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * y)
    have h1 := abs_lt.1 hc
    have h2 := abs_lt.1 hd
    have a1 : 0 < (1 - (Real.cos (2 * Real.pi * y) - Real.sin (2 * Real.pi * y))) *
        (1 + (Real.cos (2 * Real.pi * y) - Real.sin (2 * Real.pi * y))) :=
      mul_pos (by linarith) (by linarith)
    have a2 : 0 < (1 - (-Real.cos (2 * Real.pi * y) - Real.sin (2 * Real.pi * y))) *
        (1 + (-Real.cos (2 * Real.pi * y) - Real.sin (2 * Real.pi * y))) :=
      mul_pos (by linarith) (by linarith)
    nlinarith

private lemma large (x : ℝ) (k : ℕ) : ∃ h : ℝ, |h| = 1 / 4 ∧
    5 / 7 * (1 / 8 : ℝ) ^ k ≤ |WF (x + (1 / 64 : ℝ) ^ k * h) - WF x| := by
  obtain ⟨h, hh, h1⟩ := quarter ((64 : ℝ) ^ k * x)
  refine ⟨h, hh, ?_⟩
  have hB := keyB k x h
  rw [hh] at hB
  have hq : 0 ≤ (1 / 8 : ℝ) ^ k := by positivity
  have hr : 0 ≤ (1 / 64 : ℝ) ^ k := by positivity
  have h2 : (1 / 8 : ℝ) ^ k ≤
      |(1 / 8 : ℝ) ^ k * (WF ((64 : ℝ) ^ k * x + h) - WF ((64 : ℝ) ^ k * x))| := by
    rw [abs_mul, abs_of_nonneg hq]
    exact le_mul_of_one_le_right hq h1
  have h3 := (abs_le.1 (abs_abs_sub_abs_le_abs_sub (WF (x + (1 / 64 : ℝ) ^ k * h) - WF x)
    ((1 / 8 : ℝ) ^ k * (WF ((64 : ℝ) ^ k * x + h) - WF ((64 : ℝ) ^ k * x))))).1
  linarith

/-! The global Hölder bound, by induction on the scale. -/
private lemma big_case (x h : ℝ) (h1 : 1 / 64 ≤ |h|) (h2 : |h| ≤ 1) :
    |WF (x + h) - WF x| ≤ 32 * Real.sqrt |h| - 2 * |h| := by
  have hb := WF_diff (x + h) x
  have hs0 := Real.sqrt_nonneg |h|
  have hsq := Real.sq_sqrt (abs_nonneg h)
  have hs1 : 1 / 8 ≤ Real.sqrt |h| := by nlinarith
  have hs2 : Real.sqrt |h| ≤ 1 := by nlinarith
  nlinarith [mul_nonneg hs0 (sub_nonneg.2 hs2)]

private lemma holder_aux (n : ℕ) : ∀ x h : ℝ, (1 / 64 : ℝ) ^ n ≤ |h| → |h| ≤ 1 →
    |WF (x + h) - WF x| ≤ 32 * Real.sqrt |h| - 2 * |h| := by
  induction n with
  | zero =>
    intro x h h1 h2
    rw [pow_zero] at h1
    exact big_case x h (by linarith) h2
  | succ n ih =>
    intro x h h1 h2
    by_cases hb : 1 / 64 ≤ |h|
    · exact big_case x h hb h2
    · push_neg at hb
      have h64 : |64 * h| = 64 * |h| := by
        rw [abs_mul]
        norm_num
      rw [pow_succ] at h1
      have hih := ih (64 * x) (64 * h) (by rw [h64]; linarith) (by rw [h64]; linarith)
      have hsq64 : Real.sqrt (64 * |h|) = 8 * Real.sqrt |h| := by
        rw [Real.sqrt_mul (by norm_num), show (64 : ℝ) = 8 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [h64, hsq64] at hih
      have e1 := WF_rec (x + h)
      have e2 := WF_rec x
      rw [show 64 * (x + h) = 64 * x + 64 * h by ring] at e1
      have hsin := dsin x h
      have key : WF (x + h) - WF x =
          (Real.sin (2 * Real.pi * (x + h)) - Real.sin (2 * Real.pi * x))
            + 1 / 8 * (WF (64 * x + 64 * h) - WF (64 * x)) := by
        rw [e1, e2]
        ring
      rw [key]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      have hh0 := abs_nonneg h
      nlinarith

private noncomputable def wf (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WF x • EuclideanSpace.single 0 1

private lemma quot_eq (x y : ℝ) : quotient (1 / 2) wf x y = |WF x - WF y| / Real.sqrt |x - y| := by
  unfold quotient wf
  rw [← sub_smul, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs,
    Real.sqrt_eq_rpow]

private lemma holder (x y : ℝ) (hxy : x ≠ y) : quotient (1 / 2) wf x y ≤ 32 := by
  rw [quot_eq]
  have ht : 0 < |x - y| := abs_pos.2 (sub_ne_zero.2 hxy)
  have hs := Real.sqrt_pos.2 ht
  have hsq := Real.sq_sqrt ht.le
  rw [div_le_iff₀ hs]
  by_cases h1 : |x - y| ≤ 1
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht (by norm_num : (1 / 64 : ℝ) < 1)
    have := holder_aux n y (x - y) hn.le h1
    rw [show y + (x - y) = x by ring] at this
    linarith
  · push_neg at h1
    have hb := WF_diff x y
    have hs1 : 1 ≤ Real.sqrt |x - y| := by nlinarith
    linarith

private lemma r_sq (k : ℕ) : (1 / 64 : ℝ) ^ k = ((1 / 8 : ℝ) ^ k) ^ 2 := by
  rw [sq, ← mul_pow]
  norm_num

private lemma sqrt_r (k : ℕ) : Real.sqrt ((1 / 64 : ℝ) ^ k) = (1 / 8 : ℝ) ^ k := by
  rw [r_sq, Real.sqrt_sq (by positivity)]

private lemma sqrt_r4 (k : ℕ) : Real.sqrt ((1 / 64 : ℝ) ^ k * (1 / 4)) = (1 / 8 : ℝ) ^ k / 2 := by
  rw [show (1 / 64 : ℝ) ^ k * (1 / 4) = ((1 / 8 : ℝ) ^ k / 2) ^ 2 by rw [r_sq]; ring,
    Real.sqrt_sq (by positivity)]

private lemma freq_small (x : ℝ) : ∃ᶠ y in 𝓝[≠] x, quotient (1 / 2) wf x y ≤ 8 / 7 := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 64 : ℝ) < 1)
  have hr : 0 < (1 / 64 : ℝ) ^ k := by positivity
  have hq : 0 < (1 / 8 : ℝ) ^ k := by positivity
  refine ⟨x + (1 / 64 : ℝ) ^ k, hsub ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, show x + (1 / 64 : ℝ) ^ k - x = (1 / 64 : ℝ) ^ k by ring,
      abs_of_pos hr]
    exact hk
  · rw [Set.mem_compl_singleton_iff]
    intro he
    linarith
  · rw [quot_eq, show x - (x + (1 / 64 : ℝ) ^ k) = -(1 / 64 : ℝ) ^ k by ring, abs_neg,
      abs_of_pos hr, sqrt_r, abs_sub_comm, div_le_iff₀ hq]
    exact small x k

private lemma freq_large (x : ℝ) : ∃ᶠ y in 𝓝[≠] x, 10 / 7 ≤ quotient (1 / 2) wf x y := by
  rw [Filter.frequently_iff]
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hU
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 64 : ℝ) < 1)
  have hr : 0 < (1 / 64 : ℝ) ^ k := by positivity
  have hq : 0 < (1 / 8 : ℝ) ^ k := by positivity
  obtain ⟨h, hh, hbig⟩ := large x k
  have hd : |(1 / 64 : ℝ) ^ k * h| = (1 / 64 : ℝ) ^ k * (1 / 4) := by
    rw [abs_mul, abs_of_pos hr, hh]
  refine ⟨x + (1 / 64 : ℝ) ^ k * h, hsub ⟨?_, ?_⟩, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq,
      show x + (1 / 64 : ℝ) ^ k * h - x = (1 / 64 : ℝ) ^ k * h by ring, hd]
    linarith
  · rw [Set.mem_compl_singleton_iff]
    intro he
    have h0 : (1 / 64 : ℝ) ^ k * h = 0 := by linarith
    rw [h0, abs_zero] at hd
    linarith
  · rw [quot_eq, show x - (x + (1 / 64 : ℝ) ^ k * h) = -((1 / 64 : ℝ) ^ k * h) by ring, abs_neg,
      hd, sqrt_r4, abs_sub_comm, le_div_iff₀ (by positivity)]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_429966.main := by
  refine ⟨1, 1 / 2, wf, le_refl _, by norm_num, by norm_num, ⟨32, fun x y hxy => holder x y hxy⟩, ?_⟩
  have hall : ∀ x : ℝ, liminf (quotient (1 / 2) wf x) (𝓝[≠] x) <
      limsup (quotient (1 / 2) wf x) (𝓝[≠] x) := by
    intro x
    have hlo : ∀ y, 0 ≤ quotient (1 / 2) wf x y := fun y =>
      div_nonneg (norm_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hhi : ∀ y, quotient (1 / 2) wf x y ≤ 32 := by
      intro y
      by_cases hxy : x = y
      · subst hxy
        simp [quotient]
      · exact holder x y hxy
    have hb1 : IsBoundedUnder (· ≥ ·) (𝓝[≠] x) (quotient (1 / 2) wf x) :=
      isBoundedUnder_of ⟨0, hlo⟩
    have hb2 : IsBoundedUnder (· ≤ ·) (𝓝[≠] x) (quotient (1 / 2) wf x) :=
      isBoundedUnder_of ⟨32, hhi⟩
    have h1 : liminf (quotient (1 / 2) wf x) (𝓝[≠] x) ≤ 8 / 7 :=
      liminf_le_of_frequently_le (freq_small x) hb1
    have h2 : 10 / 7 ≤ limsup (quotient (1 / 2) wf x) (𝓝[≠] x) :=
      le_limsup_of_frequently_le (freq_large x) hb2
    linarith
  have hset : {x : ℝ | liminf (quotient (1 / 2) wf x) (𝓝[≠] x) <
      limsup (quotient (1 / 2) wf x) (𝓝[≠] x)} = Set.univ :=
    Set.eq_univ_of_forall hall
  rw [hset, Real.volume_univ]
  simp
