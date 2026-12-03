import OMAStatements.S_arxiv_2609_00777

open OMA.S_arxiv_2609_00777

private lemma numericMap_id (c : Cell) : numericMap id c = c := by
  cases c <;> rfl

private lemma observed_numeric {Ω : Type*} (T : Finset Ω) (f : ℝ → ℝ) (c : Ω → Cell) :
    observed T (fun ω => numericMap f (c ω)) = observed T c := by
  unfold observed
  apply Finset.filter_congr
  intro ω _
  cases h : c ω <;> simp [numericMap, h]

private lemma impute_lin {Ω : Type*} (T : Finset Ω) (c : Ω → Cell)
    (hne : (observed T c).Nonempty) (f g h : ℝ → ℝ) (α β γ : ℝ)
    (hh : ∀ x, h x = α * f x + β * g x + γ) (ω : Ω) :
    impute T (fun ω => numericMap h (c ω)) ω =
      α * impute T (fun ω => numericMap f (c ω)) ω +
      β * impute T (fun ω => numericMap g (c ω)) ω + γ := by
  have hcard : ((observed T c).card : ℝ) ≠ 0 := by
    exact_mod_cast hne.card_pos.ne'
  have hv : ∀ s ∈ observed T c,
      ((numericMap h (c s)).elim id (fun _ => (0 : ℝ))) =
        α * ((numericMap f (c s)).elim id (fun _ => (0 : ℝ))) +
        β * ((numericMap g (c s)).elim id (fun _ => (0 : ℝ))) + γ := by
    intro s hs
    unfold observed at hs
    rw [Finset.mem_filter] at hs
    obtain ⟨_, hl⟩ := hs
    cases hc : c s with
    | inl x => simp [numericMap, hc, hh]
    | inr u => simp [hc] at hl
  unfold impute
  rw [observed_numeric, observed_numeric, observed_numeric]
  rw [Finset.sum_congr rfl hv, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  cases hc : c ω with
  | inl x => simp [numericMap, hc, hh]
  | inr u =>
    simp only [hc, numericMap, Sum.elim_inr]
    field_simp

private lemma span_eq_of {Ω : Type*} (s t : Set (Ω → ℝ))
    (h1 : ∀ x ∈ s, x ∈ Submodule.span ℝ t) (h2 : ∀ x ∈ t, x ∈ Submodule.span ℝ s) :
    Submodule.span ℝ s = Submodule.span ℝ t :=
  le_antisymm (Submodule.span_le.mpr h1) (Submodule.span_le.mpr h2)

private lemma meas_numeric (f : ℝ → ℝ) (hf : Measurable f) : Measurable (numericMap f) :=
  Measurable.sumElim (measurable_inl.comp hf) measurable_inr

private lemma aff_le {Ω J : Type*} (B : Set (Ω → ℝ)) (f g u : J → Ω → ℝ)
    (hu : ∀ j, u j ∈ OMA.S_arxiv_2609_00777.affineSpan B) (hf : ∀ j, f j = g j + u j) :
    OMA.S_arxiv_2609_00777.affineSpan (B ∪ Set.range f) ≤ OMA.S_arxiv_2609_00777.affineSpan (B ∪ Set.range g) := by
  have hB : OMA.S_arxiv_2609_00777.affineSpan B ≤ OMA.S_arxiv_2609_00777.affineSpan (B ∪ Set.range g) :=
    Submodule.span_mono (Set.insert_subset_insert Set.subset_union_left)
  unfold OMA.S_arxiv_2609_00777.affineSpan
  rw [Submodule.span_le]
  intro x hx
  rcases hx with rfl | hxB | ⟨j, rfl⟩
  · exact Submodule.subset_span (Set.mem_insert _ _)
  · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl hxB))
  · rw [hf j]
    exact add_mem (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨j, rfl⟩)))
      (hB (hu j))

private lemma aff_eq {Ω J : Type*} (B : Set (Ω → ℝ)) (f g u : J → Ω → ℝ)
    (hu : ∀ j, u j ∈ OMA.S_arxiv_2609_00777.affineSpan B) (hf : ∀ j, f j = g j + u j) :
    OMA.S_arxiv_2609_00777.affineSpan (B ∪ Set.range f) = OMA.S_arxiv_2609_00777.affineSpan (B ∪ Set.range g) := by
  refine le_antisymm (aff_le B f g u hu hf) (aff_le B g f (fun j => -u j) (fun j => ?_) ?_)
  · exact neg_mem (hu j)
  · intro j; rw [hf j]; abel

private lemma const_mem {Ω : Type*} (B : Set (Ω → ℝ)) (c : ℝ) :
    (fun _ : Ω => c) ∈ OMA.S_arxiv_2609_00777.affineSpan B := by
  have : (fun _ : Ω => c) = c • (1 : Ω → ℝ) := by ext ω; simp
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_00777.main := by
  intro Ω ι J₂ J₃ T X p₂ p₃ hne
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hH2 : Measurable H₂ := by unfold H₂; fun_prop
    have hH3 : Measurable H₃ := by unfold H₃; fun_prop
    have hΦ : Measurable (fun x : ι → Cell =>
        (x, (fun j => numericMap H₂ (x (p₂ j))), (fun j => numericMap H₃ (x (p₃ j))))) := by
      refine measurable_id.prodMk (Measurable.prodMk ?_ ?_)
      · exact measurable_pi_lambda _ fun j => (meas_numeric H₂ hH2).comp (measurable_pi_apply (p₂ j))
      · exact measurable_pi_lambda _ fun j => (meas_numeric H₃ hH3).comp (measurable_pi_apply (p₃ j))
    apply le_antisymm
    · show MeasurableSpace.comap ((fun x : ι → Cell =>
        (x, (fun j => numericMap H₂ (x (p₂ j))), (fun j => numericMap H₃ (x (p₃ j))))) ∘ X)
          inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hΦ.comap_le
    · have : X = Prod.fst ∘ (fun ω => (X ω, (fun j => numericMap H₂ (X ω (p₂ j))),
          (fun j => numericMap H₃ (X ω (p₃ j))))) := rfl
      conv_lhs => rw [this]
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_fst.comap_le
  · have hne' : ∀ i, (observed T (fun ω => X ω i)).Nonempty := hne
    refine aff_eq _ _ _ (fun _ => fun _ => (-1 : ℝ)) (fun j => const_mem _ _) (fun j => ?_)
    funext ω
    have := impute_lin T (fun ω => X ω (p₂ j)) (hne' (p₂ j)) (fun x => x ^ 2) id H₂ 1 0 (-1)
      (fun x => by simp [H₂]; ring) ω
    simpa [numericMap_id] using this
  · have hne' : ∀ i, (observed T (fun ω => X ω i)).Nonempty := hne
    refine aff_eq _ _ _ (fun j => fun ω => (-2 : ℝ) * impute T (fun ω => X ω (p₃ j)) ω)
      (fun j => ?_) (fun j => ?_)
    · have : (fun ω => (-2 : ℝ) * impute T (fun ω => X ω (p₃ j)) ω) =
          (-2 : ℝ) • (impute T fun ω => X ω (p₃ j)) := by ext ω; simp
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Set.mem_insert_of_mem _ ⟨p₃ j, rfl⟩))
    · funext ω
      have := impute_lin T (fun ω => X ω (p₃ j)) (hne' (p₃ j)) (fun x => x ^ 3) id H₃ 1 (-2) 0
        (fun x => by simp [H₃]; ring) ω
      simpa [numericMap_id] using this
  · intro C m s hs
    unfold OMA.S_arxiv_2609_00777.affineSpan
    apply span_eq_of
    · rintro x (rfl | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have : (fun ω => (C j ω - m j) / s j) =
            (s j)⁻¹ • C j - (m j / s j) • (1 : Ω → ℝ) := by
          ext ω
          simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
          ring
        show (fun ω => (C j ω - m j) / s j) ∈ _
        rw [this]
        exact sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    · rintro x (rfl | ⟨j, rfl⟩)
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · have hsj := hs j
        have : C j = s j • (fun ω => (C j ω - m j) / s j) + m j • (1 : Ω → ℝ) := by
          ext ω
          simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
          field_simp
          ring
        rw [this]
        exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span
          (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
          (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
