import OMAStatements.S_arxiv_2109_13835

open OMA.S_arxiv_2109_13835
open Filter

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_13835.main := by
  intro G _ dilate hdilate γ blowDown hγ scale hscale hlarge hlim
  apply Isometry.of_dist_eq
  intro s t
  have hlim' := hlim (min s t) (max s t)
  have hs : Tendsto (fun n => dilate (scale n)⁻¹ (γ (scale n * s))) atTop (nhds (blowDown s)) :=
    hlim'.tendsto_at (by simp [min_le_iff, le_max_iff])
  have ht : Tendsto (fun n => dilate (scale n)⁻¹ (γ (scale n * t))) atTop (nhds (blowDown t)) :=
    hlim'.tendsto_at (by simp [min_le_iff, le_max_iff])
  have hd := hs.dist ht
  have heq : ∀ n, dist (dilate (scale n)⁻¹ (γ (scale n * s))) (dilate (scale n)⁻¹ (γ (scale n * t)))
      = dist s t := by
    intro n
    have hp := hscale n
    rw [hdilate _ (inv_pos.mpr hp), hγ.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub,
      abs_mul, abs_of_pos hp]
    field_simp
  simp only [heq] at hd
  exact tendsto_nhds_unique hd tendsto_const_nhds
