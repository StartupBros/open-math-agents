import OMAStatements.S_arxiv_2006_08012

open OMA.S_arxiv_2006_08012

/-- Every marginal sums to the total mass. -/
private lemma sum_marginal {n k : ℕ} (w : (Fin k → Fin n) → ℝ) (i : Fin k) :
    ∑ l, marginal w i l = ∑ j, w j := by
  unfold marginal
  exact Finset.sum_fiberwise Finset.univ (fun j => j i) w

/-- The marginal entry as a linear functional. -/
private noncomputable def margL {n k : ℕ} (i : Fin k) (l : Fin n) :
    ((Fin k → Fin n) → ℝ) →ₗ[ℝ] ℝ where
  toFun P := marginal P i l
  map_add' P Q := by simp [marginal, Finset.sum_add_distrib]
  map_smul' c P := by simp [marginal, Finset.mul_sum]

/-- Reduced marginals (all of marginal 0, and marginals i+1 without the last entry),
together with the restriction to the complement of `S`. -/
private noncomputable def phiMap (n' k' : ℕ) (S : Finset (Fin (k' + 1) → Fin (n' + 1))) :
    ((Fin (k' + 1) → Fin (n' + 1)) → ℝ) →ₗ[ℝ]
      ((Fin (n' + 1) ⊕ (Fin k' × Fin n')) ⊕ ↥Sᶜ → ℝ) :=
  LinearMap.pi (fun c => match c with
    | Sum.inl (Sum.inl l) => margL 0 l
    | Sum.inl (Sum.inr p) => margL p.1.succ p.2.castSucc
    | Sum.inr s => LinearMap.proj s.1)

/-- If the reduced marginals vanish then all marginals vanish. -/
private lemma marg_zero {n' k' : ℕ} (w : (Fin (k' + 1) → Fin (n' + 1)) → ℝ)
    (h0 : ∀ l, marginal w 0 l = 0)
    (hs : ∀ (i : Fin k') (l : Fin n'), marginal w i.succ l.castSucc = 0) :
    ∀ i l, marginal w i l = 0 := by
  have htot : ∑ j, w j = 0 := by
    rw [← sum_marginal w 0]
    simp [h0]
  intro i l
  induction i using Fin.cases with
  | zero => exact h0 l
  | succ i =>
    induction l using Fin.lastCases with
    | last =>
      have h := sum_marginal w i.succ
      rw [Fin.sum_univ_castSucc, htot] at h
      simpa [hs] using h
    | cast l => exact hs i l

/-- A nonzero tensor supported on `S` with all marginals zero, when `S` is large. -/
private lemma kernel_vec (n' k' : ℕ) (S : Finset (Fin (k' + 1) → Fin (n' + 1)))
    (hS : (n' + 1) + k' * n' < S.card) :
    ∃ w : (Fin (k' + 1) → Fin (n' + 1)) → ℝ, w ≠ 0 ∧ (∀ j, j ∉ S → w j = 0) ∧
      ∀ i l, marginal w i l = 0 := by
  have hlt : Module.finrank ℝ ((Fin (n' + 1) ⊕ (Fin k' × Fin n')) ⊕ ↥Sᶜ → ℝ) <
      Module.finrank ℝ ((Fin (k' + 1) → Fin (n' + 1)) → ℝ) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card]
    have hle := Finset.card_le_univ S
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      Finset.card_compl] at hle ⊢
    omega
  have hker := LinearMap.ker_ne_bot_of_finrank_lt (f := phiMap n' k' S) hlt
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).mp hker
  rw [LinearMap.mem_ker] at hw
  refine ⟨w, hw0, ?_, ?_⟩
  · intro j hj
    exact congrFun hw (Sum.inr ⟨j, Finset.mem_compl.mpr hj⟩)
  · apply marg_zero
    · intro l
      exact congrFun hw (Sum.inl (Sum.inl l))
    · intro i l
      exact congrFun hw (Sum.inl (Sum.inr (i, l)))

/-- An extreme point admits no nonzero perturbation direction inside its support with
zero marginals. -/
private lemma perturb {n k : ℕ} (μ : Fin k → Fin n → ℝ) (P w : (Fin k → Fin n) → ℝ)
    (hP : P ∈ (transportPolytope μ).extremePoints ℝ) (hw0 : w ≠ 0)
    (hsupp : ∀ j, P j = 0 → w j = 0) (hm : ∀ i l, marginal w i l = 0) : False := by
  rw [mem_extremePoints_iff_left] at hP
  obtain ⟨⟨hPnn, hPm⟩, hext⟩ := hP
  have hsum_nn : 0 ≤ ∑ j, |w j| / P j :=
    Finset.sum_nonneg (fun j _ => div_nonneg (abs_nonneg _) (hPnn j))
  set ε : ℝ := (1 + ∑ j, |w j| / P j)⁻¹ with hε
  have hεpos : 0 < ε := inv_pos.mpr (by linarith)
  have hbound : ∀ j, ε * |w j| ≤ P j := by
    intro j
    rcases (hPnn j).lt_or_eq with hpos | hzero
    · have h1 : |w j| / P j ≤ ∑ j, |w j| / P j :=
        Finset.single_le_sum (f := fun j => |w j| / P j)
          (fun j _ => div_nonneg (abs_nonneg _) (hPnn j)) (Finset.mem_univ j)
      rw [div_le_iff₀ hpos] at h1
      rw [hε, inv_mul_le_iff₀ (by linarith)]
      nlinarith [abs_nonneg (w j)]
    · rw [hsupp j hzero.symm, abs_zero, mul_zero]
      exact hPnn j
  have hmem : ∀ s : ℝ, |s| ≤ ε → P + s • w ∈ transportPolytope μ := by
    intro s hs
    refine ⟨fun j => ?_, fun i l => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hb := hbound j
      have hsw : |s * w j| ≤ ε * |w j| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
      have := neg_abs_le (s * w j)
      linarith
    · have hlin : marginal (P + s • w) i l = marginal P i l + s * marginal w i l := by
        simp [marginal, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hlin, hm, hPm]
      ring
  have h1 := hmem ε (by rw [abs_of_pos hεpos])
  have h2 := hmem (-ε) (by rw [abs_neg, abs_of_pos hεpos])
  have hseg : P ∈ openSegment ℝ (P + ε • w) (P + (-ε) • w) := by
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
    ext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have heq := hext _ h1 _ h2 hseg
  apply hw0
  have h3 : ε • w = 0 := by
    have := congrArg (fun x => x - P) heq
    simpa using this
  rcases smul_eq_zero.mp h3 with h | h
  · exact absurd h hεpos.ne'
  · exact h

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_08012.main := by
  intro n k μ P hP
  cases k with
  | zero =>
    calc _ ≤ (Finset.univ : Finset (Fin 0 → Fin n)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ ≤ n * 0 - 0 + 1 := by simp
  | succ k' =>
    cases n with
    | zero => simp
    | succ n' =>
      have hN : (n' + 1) * (k' + 1) - (k' + 1) + 1 = (n' + 1) + k' * n' := by
        have : (n' + 1) * (k' + 1) = (n' + 1) + k' * n' + k' := by ring
        omega
      rw [hN]
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨w, hw0, hoff, hm⟩ := kernel_vec n' k' _ hlt
      exact perturb μ P w hP hw0 (fun j hj => hoff j (by simp [hj])) hm
