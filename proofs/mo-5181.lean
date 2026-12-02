import OMAStatements.S_mo_5181

open OMA.S_mo_5181
open scoped ContDiff

-- Counterexample: the quadratic form q(y) = sum_{i,j} y_i y_j / |i - j| on the finitely
-- supported functions R -> R. Weakly smooth curves are locally finite-dimensional, so q is
-- smooth along them; but q is not continuous for the finest locally convex topology,
-- because R is not a countable union of sets on which 1/|i - j| is bounded.

private noncomputable def qf (y : ℝ →₀ ℝ) : ℝ :=
  ∑ i ∈ y.support, ∑ j ∈ y.support, y i * y j / |i - j|

private lemma qf_eq (y : ℝ →₀ ℝ) (F : Finset ℝ) (h : y.support ⊆ F) :
    qf y = ∑ i ∈ F, ∑ j ∈ F, y i * y j / |i - j| := by
  unfold qf
  rw [Finset.sum_subset h]
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_subset h
    intro j _ hj
    simp_all
  · intro i _ hi
    simp_all

private lemma supp_bound (T : Set (ℝ →₀ ℝ))
    (hT : ∀ ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ, ∃ M : ℝ, ∀ y ∈ T, |ψ y| ≤ M) :
    ∃ F : Finset ℝ, ∀ y ∈ T, y.support ⊆ F := by
  obtain ⟨b, hbT, hspan, hli⟩ := exists_linearIndependent ℝ T
  have hbfin : b.Finite := by
    by_contra hinf
    have hinf' : b.Infinite := hinf
    let e : ℕ → (ℝ →₀ ℝ) := fun n => (hinf'.natEmbedding b n : ℝ →₀ ℝ)
    have he : Function.Injective e := by
      intro m n hmn
      exact (hinf'.natEmbedding b).injective (Subtype.ext hmn)
    have hemem : ∀ n, e n ∈ b := fun n => (hinf'.natEmbedding b n).2
    have hli' : LinearIndepOn ℝ id b := hli
    let B := Module.Basis.extend hli'
    let ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ := B.constr ℝ (fun x => ((Function.invFun e (B x) : ℕ) : ℝ))
    have hψ : ∀ n : ℕ, ψ (e n) = n := by
      intro n
      have hmem : e n ∈ hli'.extend (Set.subset_univ b) :=
        hli'.subset_extend (Set.subset_univ b) (hemem n)
      have hB : B ⟨e n, hmem⟩ = e n := by simp [B, Module.Basis.coe_extend]
      rw [← hB, Module.Basis.constr_basis, hB, Function.leftInverse_invFun he n]
    obtain ⟨M, hM⟩ := hT ψ
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have h1 := hM (e n) (hbT (hemem n))
    rw [hψ n] at h1
    have h2 : (n : ℝ) ≤ |(n : ℝ)| := le_abs_self _
    linarith
  refine ⟨hbfin.toFinset.biUnion (fun v => v.support), ?_⟩
  intro y hy
  have hy' : y ∈ Submodule.span ℝ b := by
    rw [hspan]
    exact Submodule.subset_span hy
  have hle : Submodule.span ℝ b ≤
      Finsupp.supported ℝ ℝ (↑(hbfin.toFinset.biUnion (fun v => v.support)) : Set ℝ) := by
    rw [Submodule.span_le]
    intro v hv
    rw [SetLike.mem_coe, Finsupp.mem_supported]
    intro x hx
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Set.Finite.mem_toFinset]
    exact ⟨v, hv, hx⟩
  have := hle hy'
  rw [Finsupp.mem_supported] at this
  exact_mod_cast this

private lemma loc_fin (c : ℝ → (ℝ →₀ ℝ))
    (hc : ∀ ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ, Continuous fun t => ψ (c t)) (t0 : ℝ) :
    ∃ F : Finset ℝ, ∀ t ∈ Set.Icc (t0 - 1) (t0 + 1), (c t).support ⊆ F := by
  obtain ⟨F, hF⟩ := supp_bound (c '' Set.Icc (t0 - 1) (t0 + 1)) (by
    intro ψ
    obtain ⟨C, hC⟩ := (isCompact_Icc).exists_bound_of_continuousOn (hc ψ).continuousOn
    refine ⟨C, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    simpa [Real.norm_eq_abs] using hC t ht)
  exact ⟨F, fun t ht => hF _ ⟨t, ht, rfl⟩⟩

private lemma qf_smooth (c : ℝ → (ℝ →₀ ℝ))
    (hc : ∀ ψ : (ℝ →₀ ℝ) →ₗ[ℝ] ℝ, ContDiff ℝ ∞ fun t => ψ (c t)) :
    ContDiff ℝ ∞ fun t => qf (c t) := by
  rw [contDiff_iff_contDiffAt]
  intro t0
  obtain ⟨F, hF⟩ := loc_fin c (fun ψ => (hc ψ).continuous) t0
  have hco : ∀ i, ContDiff ℝ ∞ fun t => c t i := fun i => by
    simpa using hc (Finsupp.lapply i)
  have hsm : ContDiff ℝ ∞ fun t => ∑ i ∈ F, ∑ j ∈ F, c t i * c t j / |i - j| := by
    exact ContDiff.sum fun i _ => ContDiff.sum fun j _ => ((hco i).mul (hco j)).div_const _
  apply hsm.contDiffAt.congr_of_eventuallyEq
  have hI : Set.Icc (t0 - 1) (t0 + 1) ∈ nhds t0 := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hI] with t ht
  exact qf_eq _ _ (hF t ht)

private lemma close_pts (S : Set ℝ) (hS : ¬ S.Countable) (δ : ℝ) (hδ : 0 < δ) :
    ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ |i - j| < δ := by
  by_contra h
  push_neg at h
  apply hS
  have hinj : Set.InjOn (fun x : ℝ => ⌊x / δ⌋) S := by
    intro x hx y hy hxy
    by_contra hne
    have hd := h x hx y hy hne
    simp only at hxy
    have h1 := Int.floor_le (x / δ)
    have h2 := Int.lt_floor_add_one (x / δ)
    have h3 := Int.floor_le (y / δ)
    have h4 := Int.lt_floor_add_one (y / δ)
    rw [hxy] at h1 h2
    have h5 : |x / δ - y / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at h5
    linarith
  exact Set.MapsTo.countable_of_injOn (Set.mapsTo_univ _ _) hinj Set.countable_univ

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_5181.main) := by
  intro H
  obtain ⟨p, hp⟩ := H qf (fun c hc => qf_smooth c hc) 0 1 one_pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ¬ ({j : ℝ | p (Finsupp.single j 1) ≤ n}).Countable := by
    by_contra h
    push_neg at h
    apply Cardinal.not_countable_real
    have hcov : (Set.univ : Set ℝ) = ⋃ n : ℕ, {j : ℝ | p (Finsupp.single j 1) ≤ n} := by
      ext j
      simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_setOf_eq, true_iff]
      exact exists_nat_ge _
    rw [hcov]
    exact Set.countable_iUnion h
  set c : ℝ := 1 / (3 * ((n : ℝ) + 1)) with hc
  have hcpos : 0 < c := by positivity
  obtain ⟨i, hi, j, hj, hij, hd⟩ := close_pts _ hn (2 * c ^ 2) (by positivity)
  simp only [Set.mem_setOf_eq] at hi hj
  set y : ℝ →₀ ℝ := Finsupp.single i c + Finsupp.single j c with hy
  have hyi : y i = c := by
    simp [hy, Finsupp.single_apply, hij]
  have hyj : y j = c := by
    simp [hy, Finsupp.single_apply, Ne.symm hij]
  have hsupp : y.support ⊆ {i, j} := by
    rw [Finset.insert_eq, hy]
    exact Finset.Subset.trans Finsupp.support_add
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  have hq : qf y = 2 * c ^ 2 / |i - j| := by
    rw [qf_eq y {i, j} hsupp, Finset.sum_pair hij, Finset.sum_pair hij, Finset.sum_pair hij]
    rw [hyi, hyj, abs_sub_comm j i]
    simp
    ring
  have hq0 : qf 0 = 0 := by simp [qf]
  have hpy : p (y - 0) < 1 := by
    rw [sub_zero]
    have h1 : p (Finsupp.single i c) ≤ c * n := by
      rw [← Finsupp.smul_single_one, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hcpos]
      exact mul_le_mul_of_nonneg_left hi hcpos.le
    have h2 : p (Finsupp.single j c) ≤ c * n := by
      rw [← Finsupp.smul_single_one, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hcpos]
      exact mul_le_mul_of_nonneg_left hj hcpos.le
    have h3 := map_add_le_add p (Finsupp.single i c) (Finsupp.single j c)
    have h4 : c * (n : ℝ) < 1 / 2 := by
      rw [hc, div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]
      linarith
    rw [hy]
    linarith
  have h1 := hp y hpy
  rw [hq, hq0] at h1
  have hdpos : 0 < |i - j| := abs_pos.mpr (sub_ne_zero.mpr hij)
  have h2 : 1 < 2 * c ^ 2 / |i - j| := by
    rw [lt_div_iff₀ hdpos]; linarith
  have h3 : 0 ≤ 2 * c ^ 2 / |i - j| := by positivity
  rw [sub_zero, abs_of_nonneg h3] at h1
  linarith
