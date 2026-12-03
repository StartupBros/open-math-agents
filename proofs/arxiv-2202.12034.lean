import OMAStatements.S_arxiv_2202_12034

open OMA.S_arxiv_2202_12034

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_12034.main := by
  intro n A _hA x Δ
  constructor
  · rintro ⟨a, ha, b, hb, hab, hmin⟩
    let l : (Fin n → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
      { toFun := fun y => -(dotProduct y x)
        map_add' := fun y z => by simp [add_dotProduct]; abel
        map_smul' := fun c y => by simp [smul_dotProduct] }
    have hl : ∀ y, l y = -(dotProduct y x) := fun y => rfl
    let F : Set (Point n) := {c | c ∈ Δ ∧ ∀ d ∈ Δ, dotProduct c x ≤ dotProduct d x}
    refine ⟨F, ?_, ?_, ?_⟩
    · intro _
      refine ⟨l, ?_⟩
      ext c
      simp only [F, Set.mem_setOf_eq, hl, neg_le_neg_iff]
    · intro hsub
      have haF : a ∈ F := ⟨ha, fun d hd => (hmin d hd).1⟩
      have hbF : b ∈ F := ⟨hb, fun d hd => (hmin d hd).2⟩
      exact hab (hsub haF hbF)
    · intro c hc d hd
      exact hc.2 d hd
  · rintro ⟨F, hF, hns, hx⟩
    have hsub := hF.subset
    obtain ⟨a, ha, b, hb, hab⟩ := Set.not_subsingleton_iff.mp hns
    exact ⟨a, hsub ha, b, hsub hb, hab, fun c hc => ⟨hx a ha c hc, hx b hb c hc⟩⟩
