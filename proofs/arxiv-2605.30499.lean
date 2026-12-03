import OMAStatements.S_arxiv_2605_30499

open OMA.S_arxiv_2605_30499
open MeasureTheory ProbabilityTheory Set

private lemma abs_le_exp_add (y : ℝ) : |y| ≤ Real.exp y + Real.exp (-y) := by
  have h1 := Real.add_one_le_exp y
  have h2 := Real.add_one_le_exp (-y)
  have h3 := Real.exp_pos y
  have h4 := Real.exp_pos (-y)
  rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_30499.main := by
  intro Ω _ μ _ V β hβ
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hβ)
  have mem : ∀ s : ℝ, |s| < δ →
      Integrable (fun ω => Real.exp ((β + s) * (-V ω))) μ := by
    intro s hs
    have : β + s ∈ Metric.ball β δ := by
      rw [Metric.mem_ball, Real.dist_eq]; simpa using hs
    exact hball this
  have hp := mem (δ / 2) (by rw [abs_of_pos (by positivity)]; linarith)
  have hm := mem (-(δ / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  have hX : AEMeasurable (fun ω => -V ω) μ := by
    by_cases h0 : β + δ / 2 = 0
    · have hne : β + -(δ / 2) ≠ 0 := by intro h; linarith
      have := hm.aemeasurable.log.div_const (β + -(δ / 2))
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Real.log_exp]
      exact mul_div_cancel_left₀ _ hne
    · have := hp.aemeasurable.log.div_const (β + δ / 2)
      refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only [Real.log_exp]
      exact mul_div_cancel_left₀ _ h0
  simp only [Real.log_exp]
  have hg : Integrable (fun ω => (2 / δ) * (Real.exp ((β + δ / 2) * (-V ω)) +
      Real.exp ((β + -(δ / 2)) * (-V ω)))) μ := (hp.add hm).const_mul _
  refine hg.mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact ((hX.exp.pow_const β).mul hX.abs).aestronglyMeasurable
  · set x := -V ω with hx
    have h1 : Real.exp x ^ β = Real.exp (β * x) := by
      rw [← Real.exp_mul, mul_comm]
    have h2 := abs_le_exp_add (δ / 2 * x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (Real.exp_pos x) β), abs_abs, h1]
    have h3 : Real.exp ((β + δ / 2) * x) = Real.exp (β * x) * Real.exp (δ / 2 * x) := by
      rw [← Real.exp_add]; ring_nf
    have h4 : Real.exp ((β + -(δ / 2)) * x) = Real.exp (β * x) * Real.exp (-(δ / 2 * x)) := by
      rw [← Real.exp_add]; ring_nf
    rw [h3, h4]
    have hab : |δ / 2 * x| = δ / 2 * |x| := by
      rw [abs_mul, abs_of_pos (by positivity)]
    rw [hab] at h2
    have h5 : |x| ≤ 2 / δ * (Real.exp (δ / 2 * x) + Real.exp (-(δ / 2 * x))) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith
    have h6 := Real.exp_pos (β * x)
    calc Real.exp (β * x) * |x| ≤ Real.exp (β * x) * (2 / δ * (Real.exp (δ / 2 * x) +
          Real.exp (-(δ / 2 * x)))) := mul_le_mul_of_nonneg_left h5 h6.le
      _ = _ := by ring
