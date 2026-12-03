import OMAStatements.S_arxiv_2009_04606

open OMA.S_arxiv_2009_04606
open scoped ENat SimpleGraph

private lemma succ_le_of_lt' (k : ℕ) (c : ℕ∞) (h : (k : ℕ∞) < c) : (k : ℕ∞) + 1 ≤ c := by
  induction c using ENat.recTopCoe with
  | top => exact le_top
  | coe c =>
    have : k < c := by exact_mod_cast h
    exact_mod_cast Nat.succ_le_of_lt this

private lemma turan_colorable (n k : ℕ) (hk : 0 < k) : (SimpleGraph.turanGraph n k).Colorable k := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % k, Nat.mod_lt _ hk⟩) ?_⟩
  intro v w hvw hc
  apply (SimpleGraph.turanGraph_adj.1 hvw)
  simpa using congrArg Fin.val hc

private lemma contained_turan (H : FiniteGraph) (k : ℕ) (hk : 0 < k) (hc : H.2.Colorable k) :
    H.2 ⊑ SimpleGraph.turanGraph (k * H.1) k := by
  obtain ⟨C⟩ := hc
  let f : Fin H.1 → Fin (k * H.1) := fun v =>
    ⟨(C v).val + k * v.val, by
      have h1 := (C v).isLt
      have h2 := v.isLt
      nlinarith⟩
  have hmod : ∀ v, (f v).val % k = (C v).val := by
    intro v
    simp only [f]
    rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (C v).isLt
  have hdiv : ∀ v, (f v).val / k = v.val := by
    intro v
    simp only [f]
    rw [Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (C v).isLt]
    simp
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro v w hvw
    rw [SimpleGraph.turanGraph_adj, hmod, hmod]
    intro h
    exact C.valid hvw (Fin.ext h)
  · intro v w h
    apply Fin.ext
    have := congrArg (fun x => x.val / k) h
    simpa [hdiv] using this

private lemma key (F : Set FiniteGraph) (k : ℕ) (hk : 0 < k) :
    admissible F k ↔ ∀ H ∈ F, (k : ℕ∞) < H.2.chromaticNumber := by
  constructor
  · intro hadm H hH
    by_contra hle
    push_neg at hle
    have hcol : H.2.Colorable k := SimpleGraph.chromaticNumber_le_iff_colorable.1 hle
    obtain ⟨G, hT, hF⟩ := hadm (k * H.1)
    exact hF H hH ((contained_turan H k hk hcol).trans hT)
  · intro h n
    refine ⟨SimpleGraph.turanGraph n k, SimpleGraph.IsContained.refl _, ?_⟩
    intro H hH hcont
    have hcol : H.2.Colorable k := by
      obtain ⟨f, _⟩ := hcont
      obtain ⟨C⟩ := turan_colorable n k hk
      exact ⟨C.comp f⟩
    have := SimpleGraph.chromaticNumber_le_iff_colorable.2 hcol
    exact absurd (h H hH) (not_lt.2 this)

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  have hm : ∀ k : ℕ, 0 < k → (admissible F k ↔
      (k : ℕ∞) < sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F)) := by
    intro k hk
    rw [key F k hk]
    constructor
    · intro h
      have h1 : (k : ℕ∞) + 1 ≤ sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) := by
        refine le_sInf ?_
        rintro _ ⟨H, hH, rfl⟩
        exact succ_le_of_lt' k _ (h H hH)
      refine lt_of_lt_of_le ?_ h1
      exact_mod_cast Nat.lt_succ_self k
    · intro h H hH
      exact lt_of_lt_of_le h (sInf_le (Set.mem_image_of_mem _ hH))
  unfold abstractChromatic
  generalize hmdef : sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F) = m at hm ⊢
  have hS : {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ admissible F k} =
      {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < m} := by
    ext r
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro (h | ⟨k, hk, hr, ha⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hk, hr, (hm k hk).1 ha⟩
    · rintro (h | ⟨k, hk, hr, ha⟩)
      · exact Or.inl h
      · exact Or.inr ⟨k, hk, hr, (hm k hk).2 ha⟩
  rw [hS]
  induction m using ENat.recTopCoe with
  | top =>
    have h1 : ∀ k : ℕ, (k : ℕ∞) ≤ sSup {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < ⊤} := by
      intro k
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · exact le_sSup (Or.inr ⟨k, hk, rfl, ENat.coe_lt_top k⟩)
    have h2 : sSup {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < ⊤} = ⊤ := by
      by_contra hne
      obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.1 hne
      have := h1 (N + 1)
      rw [← hN] at this
      have h3 : N + 1 ≤ N := by exact_mod_cast this
      omega
    rw [h2]
    simp
  | coe n =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : sSup {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧ (k : ℕ∞) < ((0 : ℕ) : ℕ∞)} = 0 := by
        refine le_antisymm (sSup_le ?_) bot_le
        rintro r (h | ⟨k, hk, hr, hlt⟩)
        · exact h.le
        · exfalso
          have : k < 0 := by exact_mod_cast hlt
          omega
      rw [this]
      simp
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      have : sSup {r : ℕ∞ | r = 0 ∨ ∃ k : ℕ, 0 < k ∧ r = k ∧
          (k : ℕ∞) < ((n' + 1 : ℕ) : ℕ∞)} = (n' : ℕ∞) := by
        refine IsGreatest.csSup_eq ⟨?_, ?_⟩
        · rcases Nat.eq_zero_or_pos n' with rfl | hk
          · exact Or.inl rfl
          · exact Or.inr ⟨n', hk, rfl, by exact_mod_cast Nat.lt_succ_self n'⟩
        · rintro r (h | ⟨k, hk, hr, hlt⟩)
          · rw [h]; exact bot_le
          · rw [hr]
            have : k < n' + 1 := by exact_mod_cast hlt
            exact_mod_cast Nat.lt_succ_iff.1 this
      rw [this]
      have h5 : ((n' : ℕ∞) + 1) = ((n' + 1 : ℕ) : ℕ∞) := by push_cast; rfl
      rw [h5]
      symm
      exact max_eq_left (by exact_mod_cast Nat.succ_pos n')
