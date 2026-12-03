import OMAStatements.S_arxiv_2011_13987

open OMA.S_arxiv_2011_13987

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_13987.main := by
  intro d₁ d₂ hd J hJ
  obtain ⟨μ, hne, h2⟩ : ∃ μ : Fin d₂ → ℝ, μ ≠ 0 ∧ (∑ i, μ i ^ 2) = 1 := by
    refine ⟨Pi.single (⟨0, hd⟩ : Fin d₂) (1 : ℝ), ?_, ?_⟩
    · intro h0
      have := congrFun h0 ⟨0, hd⟩
      simp at this
    · simp [Pi.single_apply]
  have h := hJ μ hne
  rw [h2] at h
  have hdet : (J μ).det * (J μ).det = (-1) ^ d₁ := by
    rw [← Matrix.det_mul, h]
    simp [Matrix.det_neg]
  rcases Nat.even_or_odd d₁ with he | ho
  · exact he
  · exfalso
    rw [ho.neg_one_pow] at hdet
    nlinarith [mul_self_nonneg (J μ).det]
