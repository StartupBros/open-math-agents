import OMAStatements.S_mo_337288

open OMA.S_mo_337288

private lemma le_gradNorm {n : ℕ} (u : EuclideanSpace ℂ (Fin n) → ℂ)
    (z : EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    ‖fderiv ℝ u z (EuclideanSpace.single j 1)‖ ≤ gradNorm u z := by
  unfold gradNorm
  have h := Real.abs_le_sqrt (x := ‖fderiv ℝ u z (EuclideanSpace.single j 1)‖)
    (y := ∑ i : Fin n, (‖fderiv ℝ u z (EuclideanSpace.single i 1)‖ ^ 2 +
      ‖fderiv ℝ u z (Complex.I • EuclideanSpace.single i 1)‖ ^ 2)) ?_
  · rw [abs_of_nonneg (norm_nonneg _)] at h
    exact h
  · calc ‖fderiv ℝ u z (EuclideanSpace.single j 1)‖ ^ 2
        ≤ ‖fderiv ℝ u z (EuclideanSpace.single j 1)‖ ^ 2 +
          ‖fderiv ℝ u z (Complex.I • EuclideanSpace.single j 1)‖ ^ 2 := by
          have := sq_nonneg ‖fderiv ℝ u z (Complex.I • EuclideanSpace.single j 1)‖
          linarith
      _ ≤ _ := by
          apply Finset.single_le_sum (f := fun i : Fin n =>
            ‖fderiv ℝ u z (EuclideanSpace.single i 1)‖ ^ 2 +
              ‖fderiv ℝ u z (Complex.I • EuclideanSpace.single i 1)‖ ^ 2)
          · intro i _
            positivity
          · exact Finset.mem_univ j

theorem OMA.solution : type_of% @OMA.S_mo_337288.main := by
  intro n hn f hf δ ε hδ hε
  set j0 : Fin n := ⟨0, hn⟩ with hj0
  have hcont : ContinuousOn (fderiv ℂ f) (Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    hf.fderiv.continuousOn
  have hsub : Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2) ⊆ Metric.ball 0 1 :=
    Metric.closedBall_subset_ball (by norm_num)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)).exists_bound_of_continuousOn
    (hcont.mono hsub)
  set C' := max C 0 with hC'
  set K : ℝ := (ε + C' + 1) / δ with hK
  let φ : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (Complex.reCLM.comp
      ((EuclideanSpace.proj j0 : EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ).restrictScalars ℝ))
  let ψ : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := K • φ
  have hψ : ∀ z, ψ z = ((K * (z j0).re : ℝ) : ℂ) := by
    intro z
    simp [ψ, φ]
  refine ⟨fun z => (δ : ℂ) * Complex.exp (ψ z * Complex.I), ?_, ?_, ?_⟩
  · apply ContDiff.contDiffOn
    fun_prop
  · intro z _
    show ‖(δ : ℂ) * Complex.exp (ψ z * Complex.I)‖ ≤ δ
    rw [hψ, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hδ, mul_one]
  · intro z hz _
    have hz1 : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 :=
      Metric.ball_subset_ball (by norm_num) hz
    have hfd : DifferentiableAt ℂ f z := (hf z hz1).differentiableAt
    have hfdR : DifferentiableAt ℝ f z := hfd.restrictScalars ℝ
    have h1 := (((hasDerivAt_id (ψ z)).mul_const Complex.I).cexp).const_mul (δ : ℂ)
    have hg := h1.comp_hasFDerivAt z ψ.hasFDerivAt
    have hgd : HasFDerivAt (fun w => (δ : ℂ) * Complex.exp (ψ w * Complex.I))
        (((δ : ℂ) * (Complex.exp (id (ψ z) * Complex.I) * (1 * Complex.I))) • ψ) z := hg
    have hsum : fderiv ℝ (fun w => f w + (δ : ℂ) * Complex.exp (ψ w * Complex.I)) z =
        fderiv ℝ f z + ((δ : ℂ) * (Complex.exp (id (ψ z) * Complex.I) * (1 * Complex.I))) • ψ := by
      exact (hfdR.hasFDerivAt.add hgd).fderiv
    have hle := le_gradNorm (fun w => f w + (δ : ℂ) * Complex.exp (ψ w * Complex.I)) z j0
    rw [hsum] at hle
    have hfbound : ‖fderiv ℝ f z (EuclideanSpace.single j0 1)‖ ≤ C' := by
      rw [hfd.fderiv_restrictScalars ℝ]
      rw [ContinuousLinearMap.coe_restrictScalars']
      calc ‖fderiv ℂ f z (EuclideanSpace.single j0 1)‖
          ≤ ‖fderiv ℂ f z‖ * ‖EuclideanSpace.single j0 (1 : ℂ)‖ := (fderiv ℂ f z).le_opNorm _
        _ = ‖fderiv ℂ f z‖ := by rw [PiLp.norm_single, norm_one, mul_one]
        _ ≤ C := hC z (Metric.ball_subset_closedBall hz)
        _ ≤ C' := le_max_left _ _
    have hgval : ‖(((δ : ℂ) * (Complex.exp (id (ψ z) * Complex.I) * (1 * Complex.I))) • ψ)
        (EuclideanSpace.single j0 1)‖ = ε + C' + 1 := by
      rw [ContinuousLinearMap.smul_apply, hψ, hψ, smul_eq_mul]
      simp only [id, one_mul]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hδ]
      have hre : (EuclideanSpace.single j0 (1 : ℂ) j0).re = 1 := by simp
      rw [hre, mul_one, abs_of_nonneg]
      · rw [hK]
        field_simp
      · rw [hK]
        have : 0 ≤ C' := le_max_right _ _
        positivity
    rw [ContinuousLinearMap.add_apply] at hle
    have htri := norm_sub_norm_le
      ((((δ : ℂ) * (Complex.exp (id (ψ z) * Complex.I) * (1 * Complex.I))) • ψ)
        (EuclideanSpace.single j0 1))
      (-(fderiv ℝ f z (EuclideanSpace.single j0 1)))
    rw [norm_neg, sub_neg_eq_add, hgval] at htri
    rw [add_comm (fderiv ℝ f z (EuclideanSpace.single j0 1))] at hle
    show ε < gradNorm (fun w => f w + (δ : ℂ) * Complex.exp (ψ w * Complex.I)) z
    linarith
