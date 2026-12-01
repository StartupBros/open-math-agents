import OMAStatements.S_mo_175738

open OMA.S_mo_175738

private lemma two_smul_eq (p : ZMod 4 × ZMod 2) :
    (2 : ℕ) • p = (0, 0) ∨ (2 : ℕ) • p = (2, 0) := by
  obtain ⟨a, b⟩ := p
  revert a b
  decide

theorem OMA.solution : type_of% @OMA.S_mo_175738.main := by
  intro f
  have h2 : ((2 : ZMod 4), (0 : ZMod 2)) = (2 : ℕ) • ((1 : ZMod 4), (0 : ZMod 2)) := by decide
  rw [h2, map_nsmul]
  rcases two_smul_eq (f (1, 0)) with h | h
  · exfalso
    have h0 : f ((2 : ℕ) • ((1 : ZMod 4), (0 : ZMod 2))) = f 0 := by
      rw [map_nsmul, h, map_zero]; rfl
    have := f.injective h0
    revert this
    decide
  · exact h
