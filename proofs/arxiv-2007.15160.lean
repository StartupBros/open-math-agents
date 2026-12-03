import OMAStatements.S_arxiv_2007_15160

open OMA.S_arxiv_2007_15160
open Filter Asymptotics

private lemma count_bound {a : ℝ} (ha : 0 < a) {σ : ℝ} (hσ : 0 ≤ σ) :
    |countFamily a σ - σ / a| ≤ 1 := by
  have hset : {n : ℕ | 0 < n ∧ (n : ℝ) * a < σ} = Set.Ioo 0 ⌈σ / a⌉₊ := by
    ext n
    simp only [Set.mem_setOf_eq, Set.mem_Ioo]
    rw [Nat.lt_ceil, lt_div_iff₀ ha]
  have hcard : ({n : ℕ | 0 < n ∧ (n : ℝ) * a < σ}.ncard) = ⌈σ / a⌉₊ - 0 - 1 := by
    rw [hset, ← Finset.coe_Ioo, Set.ncard_coe_finset, Nat.card_Ioo]
  have h1 : σ / a ≤ ⌈σ / a⌉₊ := Nat.le_ceil _
  have h2 : (⌈σ / a⌉₊ : ℝ) < σ / a + 1 := Nat.ceil_lt_add_one (div_nonneg hσ ha.le)
  have h3 : 0 ≤ σ / a := div_nonneg hσ ha.le
  unfold countFamily
  rw [hcard]
  rcases hN : ⌈σ / a⌉₊ with _ | k
  · rw [hN] at h1
    simp only [Nat.cast_zero] at h1
    have : σ / a = 0 := le_antisymm h1 h3
    simp [this]
  · rw [hN] at h1 h2
    push_cast at h1 h2
    simp only [Nat.sub_zero, Nat.add_sub_cancel]
    rw [abs_le]
    constructor <;> linarith

private lemma sin_pos' (q m : ℕ) (hq : 1 ≤ q) (hm : m < q / 2) : 0 < cornerSine q m := by
  unfold cornerSine
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h2 : 2 * m + 2 ≤ q := by omega
  have h2' : (2 * (m : ℝ) + 2) ≤ q := by exact_mod_cast h2
  apply Real.sin_pos_of_pos_of_lt_pi
  · positivity
  · have : (2 * (m : ℝ) + 1) * (Real.pi / (2 * q)) ≤ Real.pi / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    linarith [Real.pi_pos]

theorem OMA.solution : type_of% @OMA.S_arxiv_2007_15160.main := by
  intro q r hq hr hqr M hM
  rw [Asymptotics.isBigO_iff]
  refine ⟨1 + q + r, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with σ hσ
  simp only [norm_one, mul_one, Real.norm_eq_abs]
  unfold edgeCount
  have hpi := Real.pi_pos
  have t0 : M * σ / Real.pi = σ / (Real.pi / M) := by field_simp
  have tq : ∀ (q' : ℕ), 1 ≤ q' → ∀ m ∈ Finset.range (q' / 2),
      M * σ / (Real.pi * cornerSine q' m) = σ / (Real.pi * cornerSine q' m / M) := by
    intro q' hq' m hm
    have := sin_pos' q' m hq' (Finset.mem_range.mp hm)
    field_simp
  rw [t0, Finset.sum_congr rfl (tq q hq), Finset.sum_congr rfl (tq r hr)]
  set e0 : ℝ := (((q * r) % 2 : ℕ) : ℝ) with he0
  have he0b : 0 ≤ e0 ∧ e0 ≤ 1 := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have : (q * r) % 2 ≤ 1 := by omega
    rw [he0]; exact_mod_cast this
  have hM' : 0 < Real.pi / M := by positivity
  have hsum : ∀ (q' : ℕ), 1 ≤ q' →
      |∑ m ∈ Finset.range (q' / 2), (countFamily (Real.pi * cornerSine q' m / M) σ -
        σ / (Real.pi * cornerSine q' m / M))| ≤ q' := by
    intro q' hq'
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ m ∈ Finset.range (q' / 2), |countFamily (Real.pi * cornerSine q' m / M) σ -
        σ / (Real.pi * cornerSine q' m / M)| ≤ 1 := by
      intro m hm
      have := sin_pos' q' m hq' (Finset.mem_range.mp hm)
      exact count_bound (by positivity) hσ
    refine (Finset.sum_le_card_nsmul _ _ 1 this).trans ?_
    simp only [Finset.card_range, nsmul_eq_mul, mul_one]
    exact_mod_cast Nat.div_le_self q' 2
  have hA : |e0 * (countFamily (Real.pi / M) σ - σ / (Real.pi / M))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg he0b.1]
    calc e0 * |countFamily (Real.pi / M) σ - σ / (Real.pi / M)| ≤ 1 * 1 :=
          mul_le_mul he0b.2 (count_bound hM' hσ) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hB := hsum q hq
  have hC := hsum r hr
  have heq : e0 * countFamily (Real.pi / M) σ +
      ∑ m ∈ Finset.range (q / 2), countFamily (Real.pi * cornerSine q m / M) σ +
      ∑ m ∈ Finset.range (r / 2), countFamily (Real.pi * cornerSine r m / M) σ -
      (e0 * (σ / (Real.pi / M)) +
        ∑ m ∈ Finset.range (q / 2), σ / (Real.pi * cornerSine q m / M) +
        ∑ m ∈ Finset.range (r / 2), σ / (Real.pi * cornerSine r m / M)) =
      e0 * (countFamily (Real.pi / M) σ - σ / (Real.pi / M)) +
      ∑ m ∈ Finset.range (q / 2), (countFamily (Real.pi * cornerSine q m / M) σ -
        σ / (Real.pi * cornerSine q m / M)) +
      ∑ m ∈ Finset.range (r / 2), (countFamily (Real.pi * cornerSine r m / M) σ -
        σ / (Real.pi * cornerSine r m / M)) := by
    simp only [Finset.sum_sub_distrib]
    ring
  rw [heq]
  calc _ ≤ |e0 * (countFamily (Real.pi / M) σ - σ / (Real.pi / M))| +
        |∑ m ∈ Finset.range (q / 2), (countFamily (Real.pi * cornerSine q m / M) σ -
          σ / (Real.pi * cornerSine q m / M))| +
        |∑ m ∈ Finset.range (r / 2), (countFamily (Real.pi * cornerSine r m / M) σ -
          σ / (Real.pi * cornerSine r m / M))| := abs_add_three _ _ _
    _ ≤ 1 + q + r := by linarith
