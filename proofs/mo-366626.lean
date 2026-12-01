import OMAStatements.S_mo_366626

open OMA.S_mo_366626 MeasureTheory AddCircle


private noncomputable def tp (c : ℕ → ℂ) (M : ℕ) (x : AddCircle (1:ℝ)) : ℂ :=
  ∑ n ∈ Finset.range M, c n * fourier (n : ℤ) x

private noncomputable def rsPair : ℕ → (ℕ → ℂ) × (ℕ → ℂ)
  | 0 => (fun _ => 1, fun _ => 1)
  | k + 1 => (fun n => if n < 2 ^ k then (rsPair k).1 n else (rsPair k).2 (n - 2 ^ k),
              fun n => if n < 2 ^ k then (rsPair k).1 n else -(rsPair k).2 (n - 2 ^ k))

private noncomputable def dl (k : ℕ) : ℝ := ((2:ℝ) ^ k) ^ (-(1/4:ℝ)) / 2
private noncomputable def ll (k : ℕ) : ℝ := ((2:ℝ) ^ k) ^ (5/8:ℝ)

private lemma intg {E : Type*} [NormedAddCommGroup E] {g : AddCircle (1:ℝ) → E}
    (hg : Continuous g) : Integrable g haarAddCircle :=
  hg.integrable_of_hasCompactSupport
    (isCompact_univ.of_isClosed_subset (isClosed_tsupport g) (Set.subset_univ _))

private lemma four_eq (n : ℤ) (t : ℝ) :
    fourier n (t : AddCircle (1:ℝ)) = Complex.exp (↑(2 * Real.pi * n * t) * Complex.I) := by
  rw [fourier_coe_apply]; congr 1; push_cast; ring

private lemma four_norm (n : ℤ) (x : AddCircle (1:ℝ)) : ‖fourier n x‖ = 1 := by
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [four_eq]; exact Complex.norm_exp_ofReal_mul_I _

private lemma int_ok (n : ℤ) (a : ℂ) :
    Integrable (fun x : AddCircle (1:ℝ) => a * fourier n x) haarAddCircle :=
  intg (continuous_const.mul (fourier n).continuous)

private lemma int_fourier (k : ℤ) :
    ∫ x, fourier k x ∂(haarAddCircle : Measure (AddCircle (1:ℝ))) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp [fourier_zero]
  · have h3 : ∀ x : AddCircle (1:ℝ),
        fourier k ((((1:ℝ) / 2 / k : ℝ) : AddCircle (1:ℝ)) + x) = -fourier k x := by
      intro x; rw [add_comm]; exact fourier_add_half_inv_index hk one_pos x
    have h2 := integral_add_left_eq_self (μ := (haarAddCircle : Measure (AddCircle (1:ℝ))))
      (fun x => fourier k x) ((((1:ℝ) / 2 / k : ℝ) : AddCircle (1:ℝ)))
    simp only [h3, integral_neg] at h2
    linear_combination (-1/2 : ℂ) * h2

private lemma tp_cont (c : ℕ → ℂ) (M : ℕ) : Continuous (tp c M) := by
  unfold tp
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (fourier (n:ℤ)).continuous

private lemma tp_memLp (c : ℕ → ℂ) (M : ℕ) (q : ENNReal) : MemLp (tp c M) q haarAddCircle := by
  refine MemLp.of_bound (tp_cont c M).aestronglyMeasurable (∑ n ∈ Finset.range M, ‖c n‖)
    (Filter.Eventually.of_forall fun x => ?_)
  unfold tp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
  rw [norm_mul, four_norm, mul_one]

private lemma coeff_tp (c : ℕ → ℂ) (M : ℕ) (m : ℤ) :
    fourierCoeff (tp c M) m = ∑ n ∈ Finset.range M, if (n:ℤ) = m then c n else 0 := by
  have e : ∀ x : AddCircle (1:ℝ), fourier (-m) x • tp c M x =
      ∑ n ∈ Finset.range M, c n * fourier (-m + n) x := by
    intro x
    rw [tp, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [fourier_add]; ring
  unfold fourierCoeff
  simp_rw [e]
  rw [integral_finsetSum _ (fun n _ => int_ok _ _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, int_fourier]
  by_cases h : (n:ℤ) = m
  · rw [if_pos (by omega), if_pos h, mul_one]
  · rw [if_neg (by omega), if_neg h, mul_zero]

private lemma flip_sum (c : ℕ → ℂ) (s : ℤ → ℂ) (M : ℕ) (x : AddCircle (1:ℝ)) :
    ∑ m ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), s m * fourierCoeff (tp c M) m * fourier m x
      = tp (fun n => s n * c n) M x := by
  simp_rw [coeff_tp, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [tp]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hmem : (n:ℤ) ∈ Finset.Icc (-(M:ℤ)) (M:ℤ) := by
    have := Finset.mem_range.mp hn
    simp only [Finset.mem_Icc]; omega
  rw [Finset.sum_eq_single (n:ℤ)]
  · rw [if_pos rfl]
  · intro b _ hb; rw [if_neg (fun h => hb h.symm)]; ring
  · intro h; exact absurd hmem h

private lemma parseval (c : ℕ → ℂ) (M : ℕ) :
    ∫ x, ‖tp c M x‖ ^ 2 ∂haarAddCircle = ∑ n ∈ Finset.range M, ‖c n‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have e : ∀ x, ((‖tp c M x‖ ^ 2 : ℝ) : ℂ) = ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
      (c a * (starRingEnd ℂ) (c b)) * fourier ((a:ℤ) + -(b:ℤ)) x := by
    intro x
    have h1 : ((‖tp c M x‖ ^ 2 : ℝ) : ℂ) = tp c M x * (starRingEnd ℂ) (tp c M x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1]
    unfold tp
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul, ← fourier_neg, fourier_add]; ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => int_ok _ _))]
  push_cast
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [integral_finsetSum _ (fun b _ => int_ok _ _)]
  simp_rw [integral_const_mul, int_fourier]
  rw [Finset.sum_eq_single a]
  · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  · intro b _ hb; rw [if_neg (by omega)]; ring
  · intro h; exact absurd ha h

private lemma to_int {p C : ℝ} (hp : 1 ≤ p) (hC : 0 ≤ C) {f g : AddCircle (1:ℝ) → ℂ}
    (h : pNorm p g ≤ C * pNorm p f) :
    ∫ x, ‖g x‖ ^ p ∂haarAddCircle ≤ C ^ p * ∫ x, ‖f x‖ ^ p ∂haarAddCircle := by
  unfold pNorm at h
  have hp0 : 0 < p := by linarith
  have hIg : 0 ≤ ∫ x, ‖g x‖ ^ p ∂haarAddCircle := integral_nonneg fun x => by positivity
  have hIf : 0 ≤ ∫ x, ‖f x‖ ^ p ∂haarAddCircle := integral_nonneg fun x => by positivity
  have h1 := Real.rpow_le_rpow (by positivity) h hp0.le
  rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hIg, ← Real.rpow_mul hIf, one_div,
    inv_mul_cancel₀ hp0.ne', Real.rpow_one, Real.rpow_one] at h1
  exact h1

private lemma circ_int (g : AddCircle (1:ℝ) → ℝ) :
    ∫ x, g x ∂haarAddCircle = ∫ t in Set.Ioc (-(1/2:ℝ)) (1/2), g (t : AddCircle (1:ℝ)) := by
  have h := AddCircle.integral_preimage 1 (-(1/2:ℝ)) g
  rw [show -(1/2:ℝ) + 1 = 1/2 by norm_num] at h
  rw [h, volume_eq_smul_haarAddCircle]
  simp

-- Rudin-Shapiro
private lemma rs_val (k n : ℕ) : ((rsPair k).1 n = 1 ∨ (rsPair k).1 n = -1) ∧
    ((rsPair k).2 n = 1 ∨ (rsPair k).2 n = -1) := by
  induction k generalizing n with
  | zero => simp [rsPair]
  | succ k ih =>
    simp only [rsPair]
    split_ifs
    · exact ⟨(ih n).1, (ih n).1⟩
    · refine ⟨(ih _).2, ?_⟩
      rcases (ih (n - 2 ^ k)).2 with h | h <;> rw [h] <;> simp

private lemma rs_mul (k n : ℕ) : (rsPair k).1 n * (rsPair k).1 n = 1 := by
  rcases (rs_val k n).1 with h | h <;> rw [h] <;> norm_num

private lemma rs_rec (k : ℕ) (x : AddCircle (1:ℝ)) :
    tp (rsPair (k+1)).1 (2 ^ (k+1)) x =
      tp (rsPair k).1 (2 ^ k) x + fourier ((2:ℤ) ^ k) x * tp (rsPair k).2 (2 ^ k) x ∧
    tp (rsPair (k+1)).2 (2 ^ (k+1)) x =
      tp (rsPair k).1 (2 ^ k) x - fourier ((2:ℤ) ^ k) x * tp (rsPair k).2 (2 ^ k) x := by
  unfold tp
  rw [pow_succ, mul_two]
  constructor
  · rw [Finset.sum_range_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun n hn => ?_
      simp only [rsPair]; rw [if_pos (Finset.mem_range.mp hn)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      simp only [rsPair]
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
      push_cast; rw [fourier_add]; ring
  · rw [Finset.sum_range_add, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun n hn => ?_
      simp only [rsPair]; rw [if_pos (Finset.mem_range.mp hn)]
    · refine Finset.sum_congr rfl fun n hn => ?_
      simp only [rsPair]
      rw [if_neg (by omega), Nat.add_sub_cancel_left]
      push_cast; rw [fourier_add]; ring

private lemma rs_sq (k : ℕ) (x : AddCircle (1:ℝ)) :
    ‖tp (rsPair k).1 (2 ^ k) x‖ ^ 2 + ‖tp (rsPair k).2 (2 ^ k) x‖ ^ 2 = 2 * 2 ^ k := by
  induction k with
  | zero => simp [tp, rsPair, fourier_zero]; norm_num
  | succ k ih =>
    obtain ⟨h1, h2⟩ := rs_rec k x
    rw [h1, h2, parallelogram_law_with_norm ℝ, norm_mul, four_norm, one_mul, ih]; ring

-- Dirichlet kernel
private lemma sin_lb (t : ℝ) (ht : |t| ≤ 1/2) : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    have h1 := Real.mul_le_sin (x := Real.pi * t) (by positivity) (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * t) = 2 * t := by field_simp
    rw [h2] at h1
    exact h1.trans (le_abs_self _)
  · rw [abs_of_neg h] at ht ⊢
    have h1 := Real.mul_le_sin (x := Real.pi * (-t)) (by nlinarith [Real.pi_pos])
      (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * (-t)) = 2 * (-t) := by field_simp
    have h3 : Real.sin (Real.pi * (-t)) = -Real.sin (Real.pi * t) := by
      rw [mul_neg, Real.sin_neg]
    rw [h2, h3] at h1
    exact h1.trans (neg_le_abs _)

private lemma z_norm (t : ℝ) (ht : |t| ≤ 1/2) :
    4 * |t| ≤ ‖Complex.exp (↑(2 * Real.pi * t) * Complex.I) - 1‖ := by
  rw [show (↑(2 * Real.pi * t) : ℂ) * Complex.I = Complex.I * ↑(2 * Real.pi * t) from mul_comm _ _,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * Real.pi * t / 2 = Real.pi * t by ring]
  have := sin_lb t ht
  linarith

private lemma D_geom (M : ℕ) (t : ℝ) : tp (fun _ => 1) M (t : AddCircle (1:ℝ)) =
    ∑ n ∈ Finset.range M, Complex.exp (↑(2 * Real.pi * t) * Complex.I) ^ n := by
  unfold tp
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [one_mul, four_eq, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma D_up (M : ℕ) (t : ℝ) (ht0 : t ≠ 0) (ht : |t| ≤ 1/2) :
    ‖tp (fun _ => 1) M (t : AddCircle (1:ℝ))‖ ≤ 1 / (2 * |t|) := by
  rw [D_geom]
  have hz1 : ‖Complex.exp (↑(2 * Real.pi * t) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h1 := z_norm t ht
  have hpos : 0 < |t| := abs_pos.mpr ht0
  have h2 : ‖(∑ n ∈ Finset.range M, Complex.exp (↑(2 * Real.pi * t) * Complex.I) ^ n) *
      (Complex.exp (↑(2 * Real.pi * t) * Complex.I) - 1)‖ ≤ 2 := by
    rw [geom_sum_mul]
    calc ‖Complex.exp (↑(2 * Real.pi * t) * Complex.I) ^ M - 1‖
        ≤ ‖Complex.exp (↑(2 * Real.pi * t) * Complex.I) ^ M‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num
  rw [norm_mul] at h2
  have h3 : ‖∑ n ∈ Finset.range M, Complex.exp (↑(2 * Real.pi * t) * Complex.I) ^ n‖ * (4 * |t|)
      ≤ 2 := le_trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma D_re (M : ℕ) (hM : 1 ≤ M) (t : ℝ) (ht : |t| ≤ 1 / (2 * Real.pi * M)) :
    (M:ℝ) / 2 ≤ ‖tp (fun _ => 1) M (t : AddCircle (1:ℝ))‖ := by
  have hre : (tp (fun _ => 1) M (t : AddCircle (1:ℝ))).re =
      ∑ n ∈ Finset.range M, Real.cos (2 * Real.pi * ((n:ℤ):ℝ) * t) := by
    unfold tp
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [one_mul, four_eq, Complex.exp_ofReal_mul_I_re]
  have hMpos : (0:ℝ) < M := by exact_mod_cast hM
  have hcos : ∀ n ∈ Finset.range M, (1:ℝ)/2 ≤ Real.cos (2 * Real.pi * ((n:ℤ):ℝ) * t) := by
    intro n hn
    have hn' : (n:ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.mp hn).le
    have hx : |2 * Real.pi * ((n:ℤ):ℝ) * t| ≤ 1 := by
      rw [Int.cast_natCast, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * Real.pi * n)]
      calc 2 * Real.pi * n * |t| ≤ 2 * Real.pi * M * (1 / (2 * Real.pi * M)) := by gcongr
        _ = 1 := by field_simp
    have h1 := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * ((n:ℤ):ℝ) * t)
    have hsq : (2 * Real.pi * ((n:ℤ):ℝ) * t) ^ 2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (2 * Real.pi * ((n:ℤ):ℝ) * t)]
    linarith
  calc (M:ℝ) / 2 = ∑ n ∈ Finset.range M, (1:ℝ)/2 := by simp; ring
    _ ≤ ∑ n ∈ Finset.range M, Real.cos (2 * Real.pi * ((n:ℤ):ℝ) * t) := Finset.sum_le_sum hcos
    _ = (tp (fun _ => 1) M (t : AddCircle (1:ℝ))).re := hre.symm
    _ ≤ ‖tp (fun _ => 1) M (t : AddCircle (1:ℝ))‖ := Complex.re_le_norm _

private lemma D_lower (p : ℝ) (hp : 0 ≤ p) (k : ℕ) :
    1 / (Real.pi * 2 ^ k) * ((2:ℝ) ^ k / 2) ^ p ≤
      ∫ x, ‖tp (fun _ => 1) (2 ^ k) x‖ ^ p ∂haarAddCircle := by
  have hM1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hMr : ((2 ^ k : ℕ) : ℝ) = (2:ℝ) ^ k := by push_cast; ring
  have hx1 : (1:ℝ) ≤ (2:ℝ) ^ k := one_le_pow₀ (by norm_num)
  set δ : ℝ := 1 / (2 * Real.pi * (2:ℝ) ^ k) with hδ
  have hδpos : 0 < δ := by positivity
  have hδlt : δ < 1/2 := by
    rw [hδ, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_three]
  rw [circ_int]
  have hsub : Set.Icc (-δ) δ ⊆ Set.Ioc (-(1/2:ℝ)) (1/2) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hint : IntegrableOn (fun t : ℝ => ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ p)
      (Set.Ioc (-(1/2:ℝ)) (1/2)) := by
    apply Continuous.integrableOn_Ioc
    exact ((tp_cont _ _).comp (AddCircle.continuous_mk' (1:ℝ))).norm.rpow_const
      (fun _ => Or.inr hp)
  calc 1 / (Real.pi * 2 ^ k) * ((2:ℝ) ^ k / 2) ^ p
      = ∫ t in Set.Ioc (-(1/2:ℝ)) (1/2),
          (Set.Icc (-δ) δ).indicator (fun _ => ((2:ℝ) ^ k / 2) ^ p) t := by
        rw [integral_indicator_const _ measurableSet_Icc, measureReal_def,
          Measure.restrict_apply measurableSet_Icc, Set.inter_eq_left.mpr hsub, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul, hδ]
        field_simp; ring
    _ ≤ ∫ t in Set.Ioc (-(1/2:ℝ)) (1/2), ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ p := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun t =>
            Set.indicator_nonneg (fun _ _ => by positivity) t
        · exact hint
        · refine Filter.Eventually.of_forall fun t => ?_
          by_cases ht : t ∈ Set.Icc (-δ) δ
          · rw [Set.indicator_of_mem ht]
            apply Real.rpow_le_rpow (by positivity) _ hp
            have := D_re (2 ^ k) hM1 t (by
              rw [hMr]; exact abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
            rw [hMr] at this
            exact this
          · rw [Set.indicator_of_notMem ht]; positivity

private lemma dl_pos (k : ℕ) : 0 < dl k := by unfold dl; positivity

private lemma dl_le (k : ℕ) : dl k ≤ 1 / 2 := by
  unfold dl
  have : ((2:ℝ) ^ k) ^ (-(1/4:ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ (by norm_num)) (by norm_num)
  linarith

private lemma D_upper (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p < 2) (k : ℕ) :
    ∫ x, ‖tp (fun _ => 1) (2 ^ k) x‖ ^ p ∂haarAddCircle ≤
      ll k ^ p * (2 * dl k) + ll k ^ (p - 2) * (2:ℝ) ^ k + (2 * dl k) ^ (-p) := by
  have hδ0 := dl_pos k
  have hδ1 := dl_le k
  have hl0 : 0 < ll k := by unfold ll; positivity
  set δ := dl k
  set l := ll k
  have hpar : ∫ x, ‖tp (fun _ => 1) (2 ^ k) x‖ ^ (2:ℝ) ∂haarAddCircle = (2:ℝ) ^ k := by
    simp_rw [Real.rpow_two]
    rw [parseval]; simp
  have hcoe : Continuous (fun t : ℝ => tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))) :=
    (tp_cont _ _).comp (AddCircle.continuous_mk' (1:ℝ))
  rw [circ_int]
  have hsub : Set.Ioo (-δ) δ ⊆ Set.Ioc (-(1/2:ℝ)) (1/2) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have i1 : IntegrableOn (fun t : ℝ => (Set.Ioo (-δ) δ).indicator (fun _ => l ^ p) t)
      (Set.Ioc (-(1/2:ℝ)) (1/2)) :=
    Integrable.indicator (continuous_const.integrableOn_Ioc) measurableSet_Ioo
  have i2 : IntegrableOn
      (fun t : ℝ => l ^ (p - 2) * ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ (2:ℝ))
      (Set.Ioc (-(1/2:ℝ)) (1/2)) :=
    (continuous_const.mul (hcoe.norm.rpow_const (fun _ => Or.inr (by norm_num)))).integrableOn_Ioc
  have i3 : IntegrableOn (fun _ : ℝ => (2 * δ) ^ (-p)) (Set.Ioc (-(1/2:ℝ)) (1/2)) :=
    continuous_const.integrableOn_Ioc
  have hI2 : ∫ t in Set.Ioc (-(1/2:ℝ)) (1/2),
      ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ (2:ℝ) = (2:ℝ) ^ k := by
    rw [← hpar]; exact (circ_int (fun x => ‖tp (fun _ => 1) (2 ^ k) x‖ ^ (2:ℝ))).symm
  calc ∫ t in Set.Ioc (-(1/2:ℝ)) (1/2), ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ p
      ≤ ∫ t in Set.Ioc (-(1/2:ℝ)) (1/2), ((Set.Ioo (-δ) δ).indicator (fun _ => l ^ p) t
          + l ^ (p - 2) * ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ (2:ℝ)
          + (2 * δ) ^ (-p)) := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => by positivity)
          ((i1.add i2).add i3) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ha0 : 0 ≤ ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ := norm_nonneg _
        have hind0 : 0 ≤ (Set.Ioo (-δ) δ).indicator (fun _ => l ^ p) t :=
          Set.indicator_nonneg (fun _ _ => by positivity) t
        have hA : 0 ≤ l ^ (p - 2) * ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ (2:ℝ) := by
          positivity
        have hB : 0 ≤ (2 * δ) ^ (-p) := by positivity
        by_cases hin : t ∈ Set.Ioo (-δ) δ
        · rw [Set.indicator_of_mem hin]
          rcases le_or_gt ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ l with hal | hal
          · have : ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ p ≤ l ^ p :=
              Real.rpow_le_rpow ha0 hal (by linarith)
            linarith
          · have ha0' : 0 < ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ := lt_trans hl0 hal
            have e : ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ p =
                ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ (p - 2) *
                ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ (2:ℝ) := by
              rw [← Real.rpow_add ha0']; congr 1; ring
            have h1 : ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ (p - 2) ≤ l ^ (p - 2) :=
              Real.rpow_le_rpow_of_nonpos hl0 hal.le (by linarith)
            have h2 : ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ p ≤
                l ^ (p - 2) * ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ (2:ℝ) := by
              rw [e]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
            linarith [Real.rpow_nonneg hl0.le p]
        · rw [Set.indicator_of_notMem hin]
          have habs : δ ≤ |t| := by
            simp only [Set.mem_Ioo, not_and_or, not_lt] at hin
            rcases hin with h | h
            · rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by linarith)]; linarith
          have ht0 : t ≠ 0 := by intro h; rw [h, abs_zero] at habs; linarith
          have hle : |t| ≤ 1/2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
          have hu := D_up (2 ^ k) t ht0 hle
          have hu2 : ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ≤ (2 * δ)⁻¹ := by
            refine hu.trans ?_
            rw [one_div]; exact inv_anti₀ (by positivity) (by linarith)
          have h3 : ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ p ≤ (2 * δ) ^ (-p) := by
            rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity)]
            exact Real.rpow_le_rpow ha0 hu2 (by linarith)
          linarith
    _ = l ^ p * (2 * δ) + l ^ (p - 2) * (2:ℝ) ^ k + (2 * δ) ^ (-p) := by
        have j12 : IntegrableOn (fun t : ℝ => (Set.Ioo (-δ) δ).indicator (fun _ => l ^ p) t
            + l ^ (p - 2) * ‖tp (fun _ => 1) (2 ^ k) (t : AddCircle (1:ℝ))‖ ^ (2:ℝ))
            (Set.Ioc (-(1/2:ℝ)) (1/2)) := i1.add i2
        rw [integral_add j12 i3, integral_add i1 i2,
          integral_indicator_const _ measurableSet_Ioo, integral_const_mul, hI2, setIntegral_const,
          measureReal_def, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub,
          Real.volume_Ioo, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
          ENNReal.toReal_ofReal (by norm_num)]
        simp only [smul_eq_mul]; ring

private lemma R_upper (p : ℝ) (hp : 0 ≤ p) (k : ℕ) :
    ∫ x, ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p ∂haarAddCircle ≤ (2 * (2:ℝ) ^ k) ^ (p / 2) := by
  have hb : ∀ x, ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p ≤ (2 * (2:ℝ) ^ k) ^ (p / 2) := by
    intro x
    have h1 := rs_sq k x
    have h2 : ‖tp (rsPair k).1 (2 ^ k) x‖ ^ 2 ≤ 2 * 2 ^ k := by
      nlinarith [sq_nonneg ‖tp (rsPair k).2 (2 ^ k) x‖]
    calc ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p = (‖tp (rsPair k).1 (2 ^ k) x‖ ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]; congr 1; push_cast; ring
      _ ≤ (2 * (2:ℝ) ^ k) ^ (p / 2) := Real.rpow_le_rpow (by positivity) h2 (by linarith)
  calc ∫ x, ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p ∂haarAddCircle
      ≤ ∫ x, (2 * (2:ℝ) ^ k) ^ (p / 2) ∂(haarAddCircle : Measure (AddCircle (1:ℝ))) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall hb)
    _ = (2 * (2:ℝ) ^ k) ^ (p / 2) := by simp

private lemma R_lower (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p < 2) (k : ℕ) :
    (2 * (2:ℝ) ^ k) ^ (p / 2 - 1) * (2:ℝ) ^ k ≤
      ∫ x, ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p ∂haarAddCircle := by
  have hB0 : 0 < 2 * (2:ℝ) ^ k := by positivity
  have hpar : ∫ x, ‖tp (rsPair k).1 (2 ^ k) x‖ ^ 2 ∂haarAddCircle = (2:ℝ) ^ k := by
    rw [parseval, Finset.sum_congr rfl (fun n _ => show ‖(rsPair k).1 n‖ ^ 2 = 1 by
      rcases (rs_val k n).1 with h | h <;> rw [h] <;> simp)]
    simp
  have hpt : ∀ x, ‖tp (rsPair k).1 (2 ^ k) x‖ ^ 2 ≤
      (2 * (2:ℝ) ^ k) ^ (1 - p / 2) * ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p := by
    intro x
    have ha0 : 0 ≤ ‖tp (rsPair k).1 (2 ^ k) x‖ := norm_nonneg _
    have h2 : ‖tp (rsPair k).1 (2 ^ k) x‖ ^ 2 ≤ 2 * (2:ℝ) ^ k := by
      have := rs_sq k x; nlinarith [sq_nonneg ‖tp (rsPair k).2 (2 ^ k) x‖]
    have e1 : ‖tp (rsPair k).1 (2 ^ k) x‖ ^ 2 =
        ‖tp (rsPair k).1 (2 ^ k) x‖ ^ (2 - p) * ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p := by
      rw [← Real.rpow_add' ha0 (by norm_num), show (2 - p + p) = ((2:ℕ):ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have e2 : ‖tp (rsPair k).1 (2 ^ k) x‖ ^ (2 - p) =
        (‖tp (rsPair k).1 (2 ^ k) x‖ ^ 2) ^ (1 - p / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0]; congr 1; push_cast; ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h2 (by linarith))
      (Real.rpow_nonneg ha0 _)
  have hint_p : Integrable (fun x => ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p) haarAddCircle :=
    intg ((tp_cont _ _).norm.rpow_const (fun _ => Or.inr (by linarith)))
  have h3 : (2:ℝ) ^ k ≤ (2 * (2:ℝ) ^ k) ^ (1 - p / 2) *
      ∫ x, ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p ∂haarAddCircle := by
    rw [← integral_const_mul]
    calc (2:ℝ) ^ k = ∫ x, ‖tp (rsPair k).1 (2 ^ k) x‖ ^ 2 ∂haarAddCircle := hpar.symm
      _ ≤ _ := integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
          (hint_p.const_mul _) (Filter.Eventually.of_forall hpt)
  have h4 : (2 * (2:ℝ) ^ k) ^ (p / 2 - 1) * (2 * (2:ℝ) ^ k) ^ (1 - p / 2) = 1 := by
    rw [← Real.rpow_add hB0, show p / 2 - 1 + (1 - p / 2) = 0 by ring, Real.rpow_zero]
  calc (2 * (2:ℝ) ^ k) ^ (p / 2 - 1) * (2:ℝ) ^ k
      ≤ (2 * (2:ℝ) ^ k) ^ (p / 2 - 1) * ((2 * (2:ℝ) ^ k) ^ (1 - p / 2) *
          ∫ x, ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p ∂haarAddCircle) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = ∫ x, ‖tp (rsPair k).1 (2 ^ k) x‖ ^ p ∂haarAddCircle := by rw [← mul_assoc, h4, one_mul]

private lemma big_case (p : ℝ) (hp : 2 < p) (C : ℝ) (hC : 0 ≤ C) :
    ∃ k : ℕ, C ^ p * (2 * (2:ℝ) ^ k) ^ (p / 2) <
      1 / (Real.pi * 2 ^ k) * ((2:ℝ) ^ k / 2) ^ p := by
  have he : 0 < p / 2 - 1 := by linarith
  have ht : Filter.Tendsto (fun k : ℕ => ((2:ℝ) ^ k) ^ (p / 2 - 1)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop he).comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  obtain ⟨k, hk⟩ := (ht.eventually_gt_atTop (C ^ p * 2 ^ (p / 2) * Real.pi * 2 ^ p)).exists
  refine ⟨k, ?_⟩
  have hx0 : 0 < (2:ℝ) ^ k := by positivity
  have hxp : ((2:ℝ) ^ k) ^ p = ((2:ℝ) ^ k) ^ (p / 2 - 1) * ((2:ℝ) ^ k) ^ (p / 2) * (2:ℝ) ^ k := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add_one hx0.ne']; congr 1; ring
  rw [Real.mul_rpow (by norm_num) hx0.le, Real.div_rpow hx0.le (by norm_num), hxp,
    div_mul_div_comm, one_mul, lt_div_iff₀ (by positivity)]
  have hA : 0 < ((2:ℝ) ^ k) ^ (p / 2) * (2:ℝ) ^ k := by positivity
  have := mul_lt_mul_of_pos_right hk hA
  linarith

private lemma small_alg (x p C : ℝ) (hx0 : 0 < x) :
    C ^ p * ((x ^ (5/8:ℝ)) ^ p * (2 * (x ^ (-(1/4:ℝ)) / 2)) + (x ^ (5/8:ℝ)) ^ (p - 2) * x +
      (2 * (x ^ (-(1/4:ℝ)) / 2)) ^ (-p)) =
      C ^ p * (2 * x ^ (p / 8 - 1 / 4) + x ^ (-(p / 4))) * x ^ (p / 2) := by
  have h2 : 2 * (x ^ (-(1/4:ℝ)) / 2) = x ^ (-(1/4:ℝ)) := by ring
  have a1 : (x ^ (5/8:ℝ)) ^ p * x ^ (-(1/4:ℝ)) = x ^ (p / 8 - 1 / 4) * x ^ (p / 2) := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0, ← Real.rpow_add hx0]; congr 1; ring
  have a2 : (x ^ (5/8:ℝ)) ^ (p - 2) * x = x ^ (p / 8 - 1 / 4) * x ^ (p / 2) := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_add_one hx0.ne', ← Real.rpow_add hx0]; congr 1; ring
  have a3 : (x ^ (-(1/4:ℝ))) ^ (-p) = x ^ (-(p / 4)) * x ^ (p / 2) := by
    rw [← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]; congr 1; ring
  rw [h2, a1, a2, a3]; ring

private lemma small_alg2 (x p : ℝ) (hx0 : 0 < x) :
    (2 * x) ^ (p / 2 - 1) * x = 2 ^ (p / 2 - 1) * x ^ (p / 2) := by
  rw [Real.mul_rpow (by norm_num) hx0.le, mul_assoc, ← Real.rpow_add_one hx0.ne',
    show p / 2 - 1 + 1 = p / 2 by ring]

private lemma small_case (p : ℝ) (hp1 : 1 ≤ p) (hp2 : p < 2) (C : ℝ) (hC : 0 ≤ C) :
    ∃ k : ℕ, C ^ p * (ll k ^ p * (2 * dl k) + ll k ^ (p - 2) * (2:ℝ) ^ k + (2 * dl k) ^ (-p)) <
      (2 * (2:ℝ) ^ k) ^ (p / 2 - 1) * (2:ℝ) ^ k := by
  have e1 : 0 < -(p / 8 - 1 / 4) := by linarith
  have e2 : 0 < p / 4 := by linarith
  have h2k := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℝ) < 2)
  have t1 : Filter.Tendsto (fun k : ℕ => ((2:ℝ) ^ k) ^ (p / 8 - 1 / 4)) Filter.atTop (nhds 0) :=
    Filter.Tendsto.congr (fun k => by simp only [Function.comp_apply, neg_neg])
      ((tendsto_rpow_neg_atTop e1).comp h2k)
  have t2 : Filter.Tendsto (fun k : ℕ => ((2:ℝ) ^ k) ^ (-(p / 4))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop e2).comp h2k
  have t := ((t1.const_mul 2).add t2).const_mul (C ^ p)
  rw [show C ^ p * (2 * 0 + 0) = 0 by ring] at t
  obtain ⟨k, hk⟩ := (t.eventually (gt_mem_nhds (show (0:ℝ) < 2 ^ (p / 2 - 1) by positivity))).exists
  refine ⟨k, ?_⟩
  have hx0 : 0 < (2:ℝ) ^ k := by positivity
  unfold ll dl
  rw [small_alg _ p C hx0, small_alg2 _ p hx0]
  exact mul_lt_mul_of_pos_right hk (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_366626.main := by
  intro p hp hH
  obtain ⟨C, hC, H⟩ := hH
  have hCp : 0 ≤ C ^ p := Real.rpow_nonneg hC p
  by_contra hp2
  rcases lt_or_gt_of_ne hp2 with hlt | hgt
  · obtain ⟨k, hk⟩ := small_case p hp hlt C hC
    have h := H (tp (fun _ => 1) (2 ^ k)) (tp_memLp _ _ _) (2 ^ k) Nat.one_le_two_pow
      (fun m => (rsPair k).1 m.toNat) (fun m => (rs_val k m.toNat).1)
    have h' : pNorm p (tp (rsPair k).1 (2 ^ k)) ≤ C * pNorm p (tp (fun _ => 1) (2 ^ k)) := by
      convert h using 2
      funext x
      rw [flip_sum]
      unfold tp
      simp
    have h3 := to_int hp hC h'
    have h4 := R_lower p hp hlt k
    have h5 := D_upper p hp hlt k
    have h6 := mul_le_mul_of_nonneg_left h5 hCp
    linarith
  · obtain ⟨k, hk⟩ := big_case p hgt C hC
    have h := H (tp (rsPair k).1 (2 ^ k)) (tp_memLp _ _ _) (2 ^ k) Nat.one_le_two_pow
      (fun m => (rsPair k).1 m.toNat) (fun m => (rs_val k m.toNat).1)
    have h' : pNorm p (tp (fun _ => 1) (2 ^ k)) ≤ C * pNorm p (tp (rsPair k).1 (2 ^ k)) := by
      convert h using 2
      funext x
      rw [flip_sum]
      unfold tp
      simp [rs_mul]
    have h3 := to_int hp hC h'
    have h4 := D_lower p (by linarith) k
    have h5 := R_upper p (by linarith) k
    have h6 := mul_le_mul_of_nonneg_left h5 hCp
    linarith
