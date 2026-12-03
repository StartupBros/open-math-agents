import OMAStatements.S_arxiv_2105_02686

open OMA.S_arxiv_2105_02686

private lemma key (a b c x₀ ν m : ℝ) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1 : x₀ * (m + 1 + 1) * a + ν * b = (m + 1) * b)
    (h2 : x₀ * (m + 1) * b + ν * c = m * c) :
    (m + 1 + 1) * a * c - (m + 1) * b ^ 2 ≠ 0 ∧
    x₀ = b * c / ((m + 1 + 1) * a * c - (m + 1) * b ^ 2) ∧
    ν = (((m + 1) ^ 2 - 1) * a * c - (m + 1) ^ 2 * b ^ 2) /
      ((m + 1 + 1) * a * c - (m + 1) * b ^ 2) := by
  have hxD : x₀ * ((m + 1 + 1) * a * c - (m + 1) * b ^ 2) = b * c := by
    linear_combination c * h1 - b * h2
  have hD : (m + 1 + 1) * a * c - (m + 1) * b ^ 2 ≠ 0 := by
    intro h
    rw [h, mul_zero] at hxD
    exact mul_ne_zero hb hc hxD.symm
  refine ⟨hD, ?_, ?_⟩
  · rw [eq_div_iff hD]; exact hxD
  · rw [eq_div_iff hD]
    linear_combination (-(m + 1) * b) * h1 + ((m + 1 + 1) * a) * h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_02686.main := by
  intro f x₀ ν hx hrec n hn hfn hfn1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  intro D
  have hDdef : D = (((m + 1 : ℕ) : ℝ) + 1) * f (m + 1 + 1) * f (m + 1 - 1)
      - ((m + 1 : ℕ) : ℝ) * (f (m + 1)) ^ 2 := rfl
  rw [hDdef]
  simp only [Nat.add_sub_cancel] at hfn1 ⊢
  have h1 := hrec (m + 1)
  have h0 := hrec m
  push_cast at h1 h0 ⊢
  obtain ⟨_, hx1, hx2⟩ := key (f (m + 1 + 1)) (f (m + 1)) (f m) x₀ ν m hfn hfn1 h1 h0
  refine ⟨?_, ?_⟩
  · exact hx1
  · exact hx2
