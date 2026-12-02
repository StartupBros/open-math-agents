import OMAStatements.S_mo_407148

open OMA.S_mo_407148

open Filter Topology Real

private lemma witness :
    ∃ (M : ℝ → Matrix (Fin 2) (Fin 2) ℝ) (q p : ℝ → Fin 2 → ℝ),
      (∀ i j : Fin 2, ContDiff ℝ 1 (fun t => M t i j)) ∧
      UniformlyPosDef (1 / 2) 4 M ∧
      IsLTVSolution 1 M q p ∧
      ¬ Filter.Tendsto q Filter.atTop (nhds 0) := by
  refine ⟨fun t => !![cos t ^ 2 + 2 * cos t * sin t + 3 * sin t ^ 2,
      sin t ^ 2 - cos t ^ 2 - 2 * cos t * sin t;
      sin t ^ 2 - cos t ^ 2 - 2 * cos t * sin t,
      3 * cos t ^ 2 - 2 * cos t * sin t + sin t ^ 2],
    fun t => ![cos t, sin t], fun t => ![-sin t, cos t], ?_, ?_, ?_, ?_⟩
  · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · simp
      fun_prop
    · simp
      fun_prop
    · simp
      fun_prop
    · simp
      fun_prop
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro t _
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro v
      have hx : (cos t * v 0 + sin t * v 1) ^ 2 + (-sin t * v 0 + cos t * v 1) ^ 2
          = v 0 ^ 2 + v 1 ^ 2 := by
        linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq t
      simp only [quadForm, Fin.sum_univ_two]
      simp
      constructor
      · nlinarith [sq_nonneg ((cos t * v 0 + sin t * v 1) - 2 * (-sin t * v 0 + cos t * v 1)),
          sq_nonneg (-sin t * v 0 + cos t * v 1), hx]
      · nlinarith [sq_nonneg ((cos t * v 0 + sin t * v 1) + (-sin t * v 0 + cos t * v 1)),
          sq_nonneg (cos t * v 0 + sin t * v 1), hx]
  · intro t _
    refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simpa using Real.hasDerivAt_cos t
    · have h : HasDerivAt (fun s => -sin s) (-cos t) t := (Real.hasDerivAt_sin t).neg
      convert h using 1
      · funext s
        simp
      · beta_reduce
        rw [Fin.sum_univ_two]
        simp
        linear_combination (-(cos t + sin t)) * Real.cos_sq_add_sin_sq t
    · simpa using Real.hasDerivAt_sin t
    · have h : HasDerivAt (fun s => cos s) (-sin t) t := Real.hasDerivAt_cos t
      convert h using 1
      · funext s
        simp
      · beta_reduce
        rw [Fin.sum_univ_two]
        simp
        linear_combination (-(sin t - cos t)) * Real.cos_sq_add_sin_sq t
  · intro h
    have h0 := tendsto_pi_nhds.1 h 0
    have h1 := tendsto_pi_nhds.1 h 1
    simp at h0 h1
    have h2 := (h0.pow 2).add (h1.pow 2)
    have h3 : Tendsto (fun t => cos t ^ 2 + sin t ^ 2) atTop (𝓝 1) := by
      simp [Real.cos_sq_add_sin_sq]
    have := tendsto_nhds_unique h3 h2
    norm_num at this

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_407148.main) := by
  intro h
  obtain ⟨M, q, p, h1, h2, h3, h4⟩ := witness
  exact h4 (h 2 (by norm_num) 1 (1 / 2) 4 one_pos M h1 h2 q p h3).1
