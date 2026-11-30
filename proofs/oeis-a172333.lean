import OMAStatements.S_oeis_a172333

open OMA.S_oeis_a172333

private lemma sig_prime (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp]

private lemma part1 (k : ℕ) (hk : 1 < k) (h : Pair k) : IsTerm (28 * (3 * k - 1)) := by
  obtain ⟨hp, hq⟩ := h
  refine ⟨by omega, ?_⟩
  have e : 28 * (3 * k - 1) + 22 = 6 * (14 * k - 1) := by omega
  rw [e]
  have h28 : ArithmeticFunction.sigma 1 28 = 56 := by
    rw [ArithmeticFunction.sigma_one_apply]; decide
  have h6 : ArithmeticFunction.sigma 1 6 = 12 := by
    rw [ArithmeticFunction.sigma_one_apply]; decide
  have c1 : Nat.Coprime 28 (3 * k - 1) := by
    have h7 : (3 * k - 1) ≠ 7 := by omega
    have h2 : (3 * k - 1) ≠ 2 := by omega
    have : Nat.Coprime (3 * k - 1) 28 := by
      have : Nat.Coprime (3 * k - 1) (2 ^ 2 * 7) := by
        apply Nat.Coprime.mul_right
        · apply Nat.Coprime.pow_right
          rw [Nat.coprime_primes hp Nat.prime_two]; exact h2
        · rw [Nat.coprime_primes hp (by norm_num)]; exact h7
      simpa using this
    exact this.symm
  have c2 : Nat.Coprime 6 (14 * k - 1) := by
    have h2 : (14 * k - 1) ≠ 2 := by omega
    have h3 : (14 * k - 1) ≠ 3 := by omega
    have : Nat.Coprime (14 * k - 1) (2 * 3) := by
      apply Nat.Coprime.mul_right
      · rw [Nat.coprime_primes hq Nat.prime_two]; exact h2
      · rw [Nat.coprime_primes hq Nat.prime_three]; exact h3
    exact (by simpa using this : Nat.Coprime (14 * k - 1) 6).symm
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c1,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c2, h28, h6, sig_prime _ hp,
    sig_prime _ hq]
  omega

private lemma N_eq (x : ℕ) : N x = K ((x + 28) / 84) := by
  unfold N K
  symm
  apply Finset.card_bij (fun k _ => 28 * (3 * k - 1))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hk
    refine ⟨⟨by omega, by omega⟩, k, by omega, h3, rfl⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_Icc] at ha hb
    omega
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, k, hk, hpair, rfl⟩ := hn
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, hpair⟩

private lemma ratio_y :
    Filter.Tendsto (fun x : ℕ => (((x + 28) / 84 : ℕ) : ℝ) / (x : ℝ)) Filter.atTop
      (nhds (1 / 84)) := by
  have hlo : Filter.Tendsto (fun x : ℕ => ((x : ℝ) + 28) / (84 * x) - 1 / (x : ℝ)) Filter.atTop
      (nhds (1 / 84)) := by
    have h1 : Filter.Tendsto (fun x : ℕ => (1 / 84 : ℝ) + (28 / 84 - 1) * (1 / (x : ℝ)))
        Filter.atTop (nhds (1 / 84 + (28 / 84 - 1) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_div_atTop_nhds_zero_nat 1))
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have : (x : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  have hhi : Filter.Tendsto (fun x : ℕ => ((x : ℝ) + 28) / (84 * x)) Filter.atTop
      (nhds (1 / 84)) := by
    have h1 : Filter.Tendsto (fun x : ℕ => (1 / 84 : ℝ) + (28 / 84) * (1 / (x : ℝ)))
        Filter.atTop (nhds (1 / 84 + (28 / 84) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_div_atTop_nhds_zero_nat 1))
    simp only [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have : (x : ℝ) ≠ 0 := by positivity
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
    have h : (x + 28 : ℕ) < ((x + 28) / 84 + 1) * 84 := by omega
    have h' : ((x : ℝ) + 28) < (((x + 28) / 84 : ℕ) + 1 : ℝ) * 84 := by exact_mod_cast h
    have e : ((x : ℝ) + 28) / (84 * x) - 1 / (x : ℝ) = (((x : ℝ) + 28) / 84 - 1) / x := by
      field_simp
    rw [e]
    apply div_le_div_of_nonneg_right _ hxpos.le
    linarith
  · filter_upwards [Filter.eventually_gt_atTop 0] with x hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
    have h : (x + 28) / 84 * 84 ≤ x + 28 := Nat.div_mul_le_self _ _
    have h' : (((x + 28) / 84 : ℕ) : ℝ) * 84 ≤ (x : ℝ) + 28 := by exact_mod_cast h
    rw [div_le_div_iff₀ hxpos (by positivity)]
    nlinarith

private lemma part2 (h : ∃ C : ℝ, 0 < C ∧
      Filter.Tendsto (fun y : ℕ => (K y : ℝ) / ((y : ℝ) / Real.log y ^ 2)) Filter.atTop
        (nhds C)) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto (fun x : ℕ => (N x : ℝ) / ((x : ℝ) / Real.log x ^ 2)) Filter.atTop
        (nhds c) := by
  obtain ⟨C, hC, hT⟩ := h
  refine ⟨C / 84, by positivity, ?_⟩
  set y : ℕ → ℕ := fun x => (x + 28) / 84 with hy
  have hyt : Filter.Tendsto y Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (f := fun x : ℕ => x / 84)
    · intro x; simp only [hy]; exact Nat.div_le_div_right (by omega)
    · exact Filter.tendsto_atTop_atTop.2 fun b => ⟨84 * b, fun a ha => by omega⟩
  have hK : Filter.Tendsto (fun x : ℕ => (K (y x) : ℝ) / (((y x : ℕ) : ℝ) / Real.log (y x) ^ 2))
      Filter.atTop (nhds C) := hT.comp hyt
  have hlogx : Filter.Tendsto (fun x : ℕ => Real.log x) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Filter.Tendsto (fun x : ℕ => Real.log (((y x : ℕ) : ℝ) / (x : ℝ))) Filter.atTop
      (nhds (Real.log (1 / 84))) :=
    (Real.continuousAt_log (by norm_num)).tendsto.comp ratio_y
  have hlr : Filter.Tendsto (fun x : ℕ => Real.log (((y x : ℕ) : ℝ) / (x : ℝ)) / Real.log x)
      Filter.atTop (nhds 0) := hq.div_atTop hlogx
  have hlr1 : Filter.Tendsto (fun x : ℕ => Real.log (y x) / Real.log x) Filter.atTop (nhds 1) := by
    have := hlr.const_add 1
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 300] with x hx
    have hy0 : 0 < y x := by simp only [hy]; omega
    have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
    have hlx : Real.log x ≠ 0 := by
      have : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
      exact (Real.log_pos this).ne'
    rw [Real.log_div (by exact_mod_cast hy0.ne') hx0.ne']
    field_simp
    ring
  have hlr2 : Filter.Tendsto (fun x : ℕ => (Real.log x / Real.log (y x)) ^ 2) Filter.atTop
      (nhds 1) := by
    have := (hlr1.inv₀ (by norm_num)).pow 2
    simp only [inv_one, one_pow] at this
    refine this.congr' ?_
    filter_upwards with x
    simp [inv_div]
  have hfin := hK.mul (ratio_y.mul hlr2)
  simp only [mul_one] at hfin
  have : C * (1 / 84) = C / 84 := by ring
  rw [this] at hfin
  refine hfin.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 300] with x hx
  have hy0 : 0 < y x := by simp only [hy]; omega
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hyr : (0 : ℝ) < ((y x : ℕ) : ℝ) := by exact_mod_cast hy0
  have hlx : Real.log x ≠ 0 := by
    have : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
    exact (Real.log_pos this).ne'
  have hly : Real.log (y x) ≠ 0 := by
    have h1 : 3 ≤ y x := by simp only [hy]; omega
    have : (1 : ℝ) < ((y x : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < y x)
    exact (Real.log_pos this).ne'
  rw [N_eq]
  field_simp
  simp only [hy]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a172333.main := by
  exact ⟨part1, part2⟩
