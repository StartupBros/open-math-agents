import OMAStatements.S_mo_319018

open OMA.S_mo_319018
open MeasureTheory Set

private noncomputable def f0 : ℝ → ℂ := Set.indicator (Set.Icc (0:ℝ) 1) (fun _ => (1:ℂ))

private lemma f0_int : Integrable f0 := by
  unfold f0
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))

private lemma young_f0 : (fun t => young ‖f0 t‖) = Set.indicator (Set.Icc (0:ℝ) 1) (fun _ => (1:ℝ)) := by
  funext t
  by_cases h : t ∈ Set.Icc (0:ℝ) 1
  · simp [f0, Set.indicator_of_mem h, young]
  · simp [f0, Set.indicator_of_notMem h, young]

private lemma young_int : Integrable (fun t => young ‖f0 t‖) := by
  rw [young_f0]
  exact (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))

private lemma young_integral : (∫ t, young ‖f0 t‖) ≤ 1 := by
  rw [young_f0, integral_indicator_const _ measurableSet_Icc]
  simp

private lemma re_aux (x t : ℝ) :
    ((1:ℂ) / ((t:ℂ) - ((x:ℂ) + (((1:ℝ):ℂ)) * Complex.I))).re = (t - x) / ((t - x) ^ 2 + 1) := by
  simp [Complex.normSq]
  ring_nf

private lemma cauchy_lower (x : ℝ) (hx : 2 ≤ x) :
    1 / (8 * Real.pi * x) ≤ ‖cauchy f0 ((x:ℂ) + (((1:ℝ):ℂ)) * Complex.I)‖ := by
  set z : ℂ := (x:ℂ) + (((1:ℝ):ℂ)) * Complex.I with hz
  have hform : (fun t : ℝ => f0 t / ((t:ℂ) - z)) =
      Set.indicator (Set.Icc (0:ℝ) 1) (fun t : ℝ => (1:ℂ) / ((t:ℂ) - z)) := by
    funext t
    by_cases h : t ∈ Set.Icc (0:ℝ) 1
    · simp [f0, Set.indicator_of_mem h]
    · simp [f0, Set.indicator_of_notMem h]
  have hJ : (∫ t : ℝ, f0 t / ((t:ℂ) - z)) = ∫ t in Set.Icc (0:ℝ) 1, (1:ℂ) / ((t:ℂ) - z) := by
    rw [hform, integral_indicator measurableSet_Icc]
  have hcont : ContinuousOn (fun t : ℝ => (1:ℂ) / ((t:ℂ) - z)) (Set.Icc (0:ℝ) 1) := by
    apply ContinuousOn.div continuousOn_const
    · fun_prop
    · intro t _ h0
      have := congrArg Complex.im h0
      simp [hz] at this
  have hint : IntegrableOn (fun t : ℝ => (1:ℂ) / ((t:ℂ) - z)) (Set.Icc (0:ℝ) 1) :=
    hcont.integrableOn_Icc
  have hre : (∫ t in Set.Icc (0:ℝ) 1, (1:ℂ) / ((t:ℂ) - z)).re =
      ∫ t in Set.Icc (0:ℝ) 1, (t - x) / ((t - x) ^ 2 + 1) := by
    have := integral_re (μ := volume.restrict (Set.Icc (0:ℝ) 1)) (𝕜 := ℂ) hint
    simp only [RCLike.re_to_complex] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    exact re_aux x t
  have hbound : ∫ t in Set.Icc (0:ℝ) 1, (t - x) / ((t - x) ^ 2 + 1) ≤ -(1 / (4 * x)) := by
    have hcont2 : ContinuousOn (fun t : ℝ => (t - x) / ((t - x) ^ 2 + 1)) (Set.Icc (0:ℝ) 1) := by
      apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro t _; positivity
    have hle : ∫ t in Set.Icc (0:ℝ) 1, (t - x) / ((t - x) ^ 2 + 1) ≤
        ∫ t in Set.Icc (0:ℝ) 1, (-(1 / (4 * x))) := by
      apply setIntegral_mono_on hcont2.integrableOn_Icc (integrableOn_const (by simp))
        measurableSet_Icc
      intro t ht
      have ht0 := ht.1
      have ht1 := ht.2
      have hxpos : 0 < x := by linarith
      rw [div_le_iff₀ (by positivity)]
      have e1 : -(1 / (4 * x)) * ((t - x) ^ 2 + 1) = -(((t - x) ^ 2 + 1) / (4 * x)) := by ring
      rw [e1, le_neg, div_le_iff₀ (by positivity)]
      have hs1 : 0 ≤ x - t - 1 := by linarith
      have hs2 : 0 ≤ 4 * x - (x - t) - 1 := by linarith
      nlinarith [mul_nonneg hs1 hs2]
    refine hle.trans ?_
    simp
  have hnorm : (1:ℝ) / (4 * x) ≤ ‖∫ t : ℝ, f0 t / ((t:ℂ) - z)‖ := by
    rw [hJ]
    have h1 := Complex.abs_re_le_norm (∫ t in Set.Icc (0:ℝ) 1, (1:ℂ) / ((t:ℂ) - z))
    rw [hre] at h1
    have h2 : 1 / (4 * x) ≤ |∫ t in Set.Icc (0:ℝ) 1, (t - x) / ((t - x) ^ 2 + 1)| := by
      have := neg_abs_le (∫ t in Set.Icc (0:ℝ) 1, (t - x) / ((t - x) ^ 2 + 1))
      linarith
    exact h2.trans h1
  unfold cauchy
  rw [norm_mul]
  have hn : ‖((2 * Complex.I * (Real.pi:ℂ))⁻¹)‖ = 1 / (2 * Real.pi) := by
    rw [norm_inv]
    simp [Real.pi_pos.le]
  rw [hn]
  have hpi := Real.pi_pos
  have hxpos : 0 < x := by linarith
  calc 1 / (8 * Real.pi * x) = 1 / (2 * Real.pi) * (1 / (4 * x)) := by field_simp; ring
    _ ≤ _ := by gcongr

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319018.main) := by
  rintro ⟨C, _, h⟩
  obtain ⟨-, h2⟩ := h f0 f0_int young_int young_integral
  have hI := (h2 1 one_pos).1
  have hI2 : IntegrableOn (fun x : ℝ => ‖cauchy f0 ((x:ℂ) + (((1:ℝ):ℂ)) * Complex.I)‖)
      (Set.Ioi 2) := hI.norm.integrableOn
  have hpi := Real.pi_pos
  have hinv : IntegrableOn (fun x : ℝ => x⁻¹) (Set.Ioi 2) := by
    have h3 : IntegrableOn (fun x : ℝ => 1 / (8 * Real.pi * x)) (Set.Ioi 2) := by
      refine hI2.mono' ?_ ?_
      · exact (by fun_prop : Measurable (fun x : ℝ => 1 / (8 * Real.pi * x))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx2 : (2:ℝ) ≤ x := le_of_lt hx
        have hxpos : 0 < x := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact cauchy_lower x hx2
    have h4 : IntegrableOn (fun x : ℝ => 8 * Real.pi * (1 / (8 * Real.pi * x))) (Set.Ioi 2) :=
      h3.const_mul _
    refine h4.congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hxpos : 0 < x := by have := hx.out; linarith
    simp only
    field_simp
  exact not_integrableOn_Ioi_inv hinv
