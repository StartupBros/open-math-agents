import OMAStatements.S_arxiv_2402_15311

open OMA.S_arxiv_2402_15311

open Filter Topology Set

/-- Just to the right of `x`, a function that is positive at `x`, or vanishes at `x` with
positive right derivative, stays nonnegative. -/
private lemma right_nonneg {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ici 0) x) (hx : 0 ≤ x)
    (h : 0 < f x ∨ (f x = 0 ∧ 0 < f')) :
    ∀ᶠ t in 𝓝[>] x, 0 ≤ f t := by
  have hsub : Set.Ioi x ⊆ Set.Ici 0 := fun t ht => Set.mem_Ici.mpr (le_trans hx (le_of_lt ht))
  rcases h with h | ⟨h1, h2⟩
  · have hc : ContinuousWithinAt f (Set.Ioi x) x := hf.continuousWithinAt.mono hsub
    have hev : ∀ᶠ t in 𝓝[>] x, 0 < f t := hc.eventually (lt_mem_nhds h)
    exact hev.mono (fun t ht => le_of_lt ht)
  · have hd : HasDerivWithinAt f f' (Set.Ioi x) x := hf.mono hsub
    rw [hasDerivWithinAt_iff_tendsto_slope' (show x ∉ Set.Ioi x from lt_irrefl x)] at hd
    have h3 : ∀ᶠ t in 𝓝[>] x, 0 < slope f x t := hd.eventually (lt_mem_nhds h2)
    filter_upwards [h3, self_mem_nhdsWithin] with t ht htx
    rw [slope_def_field, h1, sub_zero] at ht
    have htx' : 0 < t - x := sub_pos.mpr htx
    exact le_of_lt ((div_pos_iff_of_pos_right htx').mp ht)

/-- A function continuous at `x > 0` (within `[0, ∞)`) and nonnegative on `[0, x)` is
nonnegative at `x`. -/
private lemma left_nonneg {f : ℝ → ℝ} {x : ℝ}
    (hf : ContinuousWithinAt f (Set.Ici 0) x) (hx : 0 < x)
    (h : ∀ s, 0 ≤ s → s < x → 0 ≤ f s) : 0 ≤ f x := by
  have hc : ContinuousAt f x := hf.continuousAt (Ici_mem_nhds hx)
  have hev : ∀ᶠ s in 𝓝[<] x, 0 ≤ f s := by
    filter_upwards [Ioo_mem_nhdsLT hx] with s hs
    exact h s (le_of_lt hs.1) hs.2
  exact ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) hev

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15311.main := by
  intro V _ N a u v du dv ha hu hv hineq h0
  have hw : ∀ t, 0 ≤ t → ∀ i,
      HasDerivWithinAt (fun s => u s i - v s i) (du t i - dv t i) (Set.Ici 0) t :=
    fun t ht i => (hu t ht i).sub (hv t ht i)
  by_contra hcon
  push Not at hcon
  obtain ⟨t0, ht0, i0, hi0⟩ := hcon
  obtain ⟨S, hS⟩ : ∃ S : Set ℝ, S = {t | 0 ≤ t ∧ ∃ i, u t i - v t i < 0} := ⟨_, rfl⟩
  have hmem : ∀ t, t ∈ S ↔ (0 ≤ t ∧ ∃ i, u t i - v t i < 0) := by
    intro t
    rw [hS]
    rfl
  have hSne : S.Nonempty := ⟨t0, (hmem t0).mpr ⟨ht0, i0, by linarith⟩⟩
  have hSbdd : BddBelow S := ⟨0, fun t ht => ((hmem t).mp ht).1⟩
  obtain ⟨ts, hts⟩ : ∃ ts, ts = sInf S := ⟨_, rfl⟩
  have hts0 : 0 ≤ ts := by
    rw [hts]
    exact le_csInf hSne (fun t ht => ((hmem t).mp ht).1)
  -- before `ts`, the difference is nonnegative everywhere
  have hbefore : ∀ s, 0 ≤ s → s < ts → ∀ i, 0 ≤ u s i - v s i := by
    intro s hs hst i
    have hns : s ∉ S := notMem_of_lt_csInf (by rw [← hts]; exact hst) hSbdd
    by_contra hneg
    push Not at hneg
    exact hns ((hmem s).mpr ⟨hs, i, hneg⟩)
  -- at `ts`, the difference is nonnegative everywhere
  have hat : ∀ i, 0 ≤ u ts i - v ts i := by
    intro i
    rcases eq_or_lt_of_le hts0 with h | h
    · rw [← h]
      linarith [h0 i]
    · exact left_nonneg (f := fun s => u s i - v s i) (hw ts hts0 i).continuousWithinAt h
        (fun s hs hst => hbefore s hs hst i)
  -- just after `ts`, the difference stays nonnegative everywhere
  have hright : ∀ᶠ t in 𝓝[>] ts, ∀ i, 0 ≤ u t i - v t i := by
    rw [Filter.eventually_all]
    intro i
    apply right_nonneg (hw ts hts0 i) hts0
    rcases eq_or_lt_of_le (hat i) with h | h
    · right
      refine ⟨h.symm, ?_⟩
      have h1 := hineq ts hts0 i
      have h2 : ∑ j ∈ N i, a ts i j * (v ts j - v ts i) ≤
          ∑ j ∈ N i, a ts i j * (u ts j - u ts i) := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (ha ts hts0 i j hj)
        have := hat j
        linarith
      show 0 < du ts i - dv ts i
      linarith
    · left
      exact h
  obtain ⟨e, he, hesub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hright
  have he' : sInf S < e := by
    rw [← hts]
    exact he
  obtain ⟨s, hsS, hse⟩ := exists_lt_of_csInf_lt hSne he'
  have hts_s : ts ≤ s := by
    rw [hts]
    exact csInf_le hSbdd hsS
  obtain ⟨hs0, j, hj⟩ := (hmem s).mp hsS
  rcases eq_or_lt_of_le hts_s with h | h
  · rw [← h] at hj
    linarith [hat j]
  · have := hesub ⟨h, hse⟩
    have hj' : 0 ≤ u s j - v s j := this j
    linarith
