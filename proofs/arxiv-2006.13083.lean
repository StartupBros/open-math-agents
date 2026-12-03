import OMAStatements.S_arxiv_2006_13083

open OMA.S_arxiv_2006_13083
open Polynomial

private lemma coeff_pow_one_add (g : Polynomial ℤ) (d n : ℕ) (hn : d ≤ n) :
    ((1 + X * g) ^ n).coeff d =
      ∑ k ∈ Finset.range (d + 1), (n.choose k : ℤ) * ((X * g) ^ k).coeff d := by
  rw [show (1 + X * g) = X * g + 1 from add_comm _ _, add_pow, finset_sum_coeff]
  have : ∀ m ∈ Finset.range (n + 1),
      ((X * g) ^ m * 1 ^ (n - m) * (n.choose m : Polynomial ℤ)).coeff d =
        (n.choose m : ℤ) * ((X * g) ^ m).coeff d := by
    intro m _
    rw [one_pow, mul_one, Polynomial.coeff_mul_natCast]
    ring
  rw [Finset.sum_congr rfl this]
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  · intro k hk hk'
    simp only [Finset.mem_range] at hk hk'
    have hkd : d < k := by omega
    rw [mul_pow, Polynomial.coeff_X_pow_mul']
    simp [Nat.not_le.2 hkd]

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_13083.main := by
  intro f hf j
  by_cases hj : 0 ≤ j
  swap
  · refine ⟨0, 0, fun n _ => ?_⟩
    simp [integerCoeff, hj]
  lift j to ℕ using hj
  have hic : ∀ n : ℕ, integerCoeff (f ^ n) (j : ℤ) = (f ^ n).coeff j := by
    intro n; simp [integerCoeff]
  rcases hf with h0 | h1
  · obtain ⟨g, hg⟩ := Polynomial.X_dvd_iff.2 h0
    refine ⟨0, j + 1, fun n hn => ?_⟩
    rw [hic, hg, mul_pow, Polynomial.coeff_X_pow_mul']
    have : ¬ n ≤ j := by omega
    simp [this]
  · have hX : X ∣ f - 1 := by
      rw [Polynomial.X_dvd_iff]; simp [h1]
    obtain ⟨g, hg⟩ := hX
    have hf' : f = 1 + X * g := by rw [← hg]; ring
    refine ⟨∑ k ∈ Finset.range (j + 1),
      Polynomial.C ((((X * g) ^ k).coeff j : ℚ) / (k.factorial : ℚ)) * descPochhammer ℚ k,
      j, fun n hn => ?_⟩
    rw [hic, hf', coeff_pow_one_add g j n hn]
    simp only [Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
      descPochhammer_eval_eq_descFactorial]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    have hfk : (k.factorial : ℚ) ≠ 0 := by positivity
    have := Nat.descFactorial_eq_factorial_mul_choose n k
    have h2 : (n.descFactorial k : ℚ) = k.factorial * n.choose k := by exact_mod_cast this
    rw [h2]
    first | (field_simp; done) | (field_simp; ring)
