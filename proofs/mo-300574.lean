import OMAStatements.S_mo_300574

open MeasureTheory ProbabilityTheory Filter Topology Finset OMA.S_mo_300574

private noncomputable def avg300 (x : ℕ → ℝ) (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∑ i ∈ range n, x i

private lemma avg300_add (x y : ℕ → ℝ) (n : ℕ) :
    avg300 (x + y) n = avg300 x n + avg300 y n := by
  simp [avg300, sum_add_distrib, mul_add]

private lemma avg300_sub (x y : ℕ → ℝ) (n : ℕ) :
    avg300 (x - y) n = avg300 x n - avg300 y n := by
  simp [avg300, sum_sub_distrib, mul_sub]

private lemma avg300_const (c : ℝ) : Tendsto (avg300 (fun _ => c)) atTop (𝓝 c) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [avg300, sum_const, card_range, nsmul_eq_mul]
  field_simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300574.main) := by
  intro H
  have hprob : IsProbabilityMeasure cubeMeasure := by
    unfold cubeMeasure
    infer_instance
  have hind : iIndepFun (fun i (ω : ℕ → ℝ) => ω i) cubeMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ => unif) (X := fun _ x => x) (fun _ => measurable_id)
  have hmap : ∀ i, cubeMeasure.map (fun ω : ℕ → ℝ => ω i) = unif := fun i =>
    Measure.infinitePi_map_eval (fun _ : ℕ => unif) i
  have hident : ∀ i, IdentDistrib (fun ω : ℕ → ℝ => ω i) (fun ω => ω 0) cubeMeasure cubeMeasure := by
    intro i
    refine ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, ?_⟩
    rw [hmap i, hmap 0]
  have hint : Integrable (fun ω : ℕ → ℝ => ω 0) cubeMeasure := by
    have h1 : Integrable (fun x : ℝ => x) unif :=
      (continuous_id.integrableOn_Icc : IntegrableOn (fun x : ℝ => x) (Set.Icc (-1/2 : ℝ) (1/2)) volume)
    rw [← hmap 0] at h1
    exact (integrable_map_measure (f := fun ω : ℕ → ℝ => ω 0) (g := fun x : ℝ => x)
      measurable_id.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).mp h1
  have hlaw := ProbabilityTheory.strong_law_ae (μ := cubeMeasure) (fun i (ω : ℕ → ℝ) => ω i) hint
    (fun i j hij => hind.indepFun hij) hident
  set m : ℝ := ∫ ω, ω 0 ∂cubeMeasure with hm
  set Bad : Set (ℕ → ℝ) := {ω | ¬ Tendsto (avg300 ω) atTop (𝓝 m)} with hBad
  have hBad0 : cubeMeasure Bad = 0 := by
    have := ae_iff.mp hlaw
    exact this
  have hcube : MeasurableSet (cube (1/2 : ℝ)) := by
    have : cube (1/2 : ℝ) = ⋂ n, {x : ℕ → ℝ | |x n| ≤ 1/2} := by
      ext x
      simp [cube]
    rw [this]
    exact MeasurableSet.iInter fun n => measurableSet_le (by fun_prop) measurable_const
  have hcc : cubeMeasure (cube (1/2 : ℝ))ᶜ = 0 := by
    have hset : MeasurableSet {y : ℝ | 1/2 < |y|} := measurableSet_lt measurable_const (by fun_prop)
    have : (cube (1/2 : ℝ))ᶜ = ⋃ n, (fun x : ℕ → ℝ => x n) ⁻¹' {y : ℝ | 1/2 < |y|} := by
      ext x
      simp [cube]
    rw [this, measure_iUnion_null_iff]
    intro n
    rw [← Measure.map_apply (measurable_pi_apply n) hset, hmap n]
    show volume.restrict (Set.Icc (-1/2 : ℝ) (1/2)) {y : ℝ | 1/2 < |y|} = 0
    rw [Measure.restrict_apply hset]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro h1 h2 h3
    rcases lt_abs.mp h1 with h | h <;> linarith
  set A : Set (ℕ → ℝ) := cube (1/2 : ℝ) ∩ (toMeasurable cubeMeasure Bad)ᶜ with hA
  have hAmeas : MeasurableSet A := hcube.inter (measurableSet_toMeasurable _ _).compl
  have hAsub : A ⊆ cube (1/2) := Set.inter_subset_left
  have hAc : cubeMeasure Aᶜ = 0 := by
    rw [hA, Set.compl_inter, compl_compl]
    exact measure_union_null hcc (by rw [measure_toMeasurable]; exact hBad0)
  have hApos : 0 < cubeMeasure A := by
    have h := measure_add_measure_compl (μ := cubeMeasure) hAmeas
    rw [hAc, add_zero, measure_univ] at h
    rw [h]
    exact one_pos
  have hgood : ∀ {x : ℕ → ℝ}, x ∈ A → Tendsto (avg300 x) atTop (𝓝 m) := by
    intro x hx
    by_contra hcon
    exact hx.2 (subset_toMeasurable cubeMeasure Bad hcon)
  obtain ⟨s, -, ε, hε, hcov⟩ := H A A hAmeas hAmeas hAsub hAsub hApos hApos
  have h0 : (0 : ℕ → ℝ) ∈ cube 1 := by
    intro n
    simp
  have h1 : (fun _ : ℕ => (1 : ℝ)) ∈ cube 1 := by
    intro n
    simp
  obtain ⟨a0, ha0, b0, hb0, e0⟩ := hcov 0 h0
  obtain ⟨a1, ha1, b1, hb1, e1⟩ := hcov _ h1
  have key : (a1 + b1) - (a0 + b0) = fun _ => ε := by
    rw [← e0, ← e1]
    funext n
    simp
  have lim1 : Tendsto (avg300 ((a1 + b1) - (a0 + b0))) atTop (𝓝 ((m + m) - (m + m))) := by
    have := ((hgood ha1).add (hgood hb1)).sub ((hgood ha0).add (hgood hb0))
    refine this.congr (fun n => ?_)
    rw [avg300_sub, avg300_add, avg300_add]
  rw [key, sub_self] at lim1
  have := tendsto_nhds_unique (avg300_const ε) lim1
  linarith
