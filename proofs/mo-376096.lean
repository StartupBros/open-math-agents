import OMAStatements.S_mo_376096

open OMA.S_mo_376096
open Filter Topology

/-- The telescoping weights `(1 / (m + 1)) ^ (k + 1)`. -/
private noncomputable def g (k m : ℕ) : ℝ := (1 / ((m : ℝ) + 1)) ^ (k + 1)

/-- The double-series term `binom(j + k + 1, k) / (m + 2) ^ (j + k + 2)`. -/
private noncomputable def a (k m j : ℕ) : ℝ :=
  ((j + k + 1).choose k : ℝ) * (1 / ((m : ℝ) + 2)) ^ (j + k + 2)

private lemma a_nonneg (k m j : ℕ) : 0 ≤ a k m j := by
  unfold a
  positivity

private lemma row (k m : ℕ) : HasSum (fun j => a k m j) (g k m - g k (m + 1)) := by
  set r : ℝ := 1 / ((m : ℝ) + 2) with hr
  have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hm]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hnorm : ‖r‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]
    exact hr1
  have h0 := hasSum_choose_mul_geometric_of_norm_lt_one k hnorm
  have h1 := (hasSum_nat_add_iff' 1).mpr h0
  have h2 := h1.mul_left (r ^ (k + 1))
  have h1r : 1 - r = ((m : ℝ) + 1) / ((m : ℝ) + 2) := by
    rw [hr]
    field_simp
    ring
  have hq : r / (1 - r) = 1 / ((m : ℝ) + 1) := by
    rw [h1r, hr]
    field_simp
  have hfun : (fun j => a k m j) =
      fun i : ℕ => r ^ (k + 1) * (((i + 1 + k).choose k : ℝ) * r ^ (i + 1)) := by
    funext j
    unfold a
    rw [← hr, show j + 1 + k = j + k + 1 by omega, show j + k + 2 = (k + 1) + (j + 1) by omega,
      pow_add]
    ring
  have hval : g k m - g k (m + 1) = r ^ (k + 1) * (1 / (1 - r) ^ (k + 1) -
      ∑ i ∈ Finset.range 1, ((i + k).choose k : ℝ) * r ^ i) := by
    rw [Finset.sum_range_one]
    simp only [zero_add, Nat.choose_self, Nat.cast_one, pow_zero, mul_one]
    rw [mul_sub, mul_one, mul_one_div, ← div_pow, hq, hr]
    unfold g
    push_cast
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
  rw [hfun, hval]
  exact h2

private lemma tele (k : ℕ) : HasSum (fun m => g k m - g k (m + 1)) 1 := by
  have hnn : ∀ m, 0 ≤ g k m - g k (m + 1) := fun m => (row k m).nonneg (fun j => a_nonneg k m j)
  rw [hasSum_iff_tendsto_nat_of_nonneg hnn]
  have hg0 : g k 0 = 1 := by
    unfold g
    simp
  have hlim : Tendsto (fun N => g k N) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow (k + 1)
    rw [zero_pow (Nat.succ_ne_zero k)] at this
    exact this
  have hfun : (fun N => ∑ i ∈ Finset.range N, (g k i - g k (i + 1))) = fun N => g k 0 - g k N := by
    funext N
    exact Finset.sum_range_sub' (g k) N
  rw [hfun, hg0]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim

private lemma zeta_sub (n : ℕ) (hn : 2 ≤ n) :
    riemannZeta (n : ℂ) - 1 = ((∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ n : ℝ) : ℂ) := by
  have hs : Summable (fun m : ℕ => 1 / (m : ℝ) ^ n) := Real.summable_one_div_nat_pow.mpr (by omega)
  rw [zeta_nat_eq_tsum_of_gt_one (by omega)]
  have e1 : (∑' m : ℕ, 1 / (m : ℂ) ^ n) = ((∑' m : ℕ, 1 / (m : ℝ) ^ n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun m => by simp)
  have e2 : (∑' m : ℕ, 1 / (m : ℝ) ^ n) = 1 + ∑' m : ℕ, (1 / ((m : ℝ) + 2)) ^ n := by
    rw [← hs.sum_add_tsum_nat_add 2]
    have hfin : ∑ i ∈ Finset.range 2, 1 / (i : ℝ) ^ n = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      rw [Nat.cast_zero, zero_pow (by omega), div_zero, zero_add, Nat.cast_one, one_pow, div_one]
    rw [hfin]
    congr 1
    apply tsum_congr
    intro i
    push_cast
    rw [one_div_pow]
  rw [e1, e2]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_376096.main := by
  intro k
  have hrow : ∀ j : ℕ, ((j + k + 1).choose k : ℂ) * (riemannZeta ((j + k + 2 : ℕ) : ℂ) - 1) =
      ((∑' m : ℕ, a k m j : ℝ) : ℂ) := by
    intro j
    rw [zeta_sub (j + k + 2) (by omega)]
    unfold a
    rw [tsum_mul_left]
    push_cast
    ring
  rw [tsum_congr hrow, ← Complex.ofReal_tsum]
  have hsum : Summable (Function.uncurry (a k)) := by
    refine (summable_prod_of_nonneg (fun p => a_nonneg k p.1 p.2)).mpr
      ⟨fun m => (row k m).summable, ?_⟩
    show Summable fun m => ∑' j, a k m j
    have hf : (fun m => ∑' j, a k m j) = fun m => g k m - g k (m + 1) := by
      funext m
      exact (row k m).tsum_eq
    rw [hf]
    exact (tele k).summable
  rw [hsum.tsum_comm, tsum_congr (fun m => (row k m).tsum_eq), (tele k).tsum_eq]
  simp
