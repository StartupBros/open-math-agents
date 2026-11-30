import OMAStatements.S_mo_216030

open OMA.S_mo_216030

private def eqv1 {G : Type*} [Group G] (S : Finset G) :
    {ab : G × G // (ab.1 * ab.2)⁻¹ ∈ S} ≃ G × S where
  toFun ab := (ab.1.1, ⟨(ab.1.1 * ab.1.2)⁻¹, ab.2⟩)
  invFun p := ⟨(p.1, p.1⁻¹ * (p.2.1)⁻¹), by simp [p.2.2]⟩
  left_inv ab := by
    rcases ab with ⟨⟨a, b⟩, h⟩
    ext <;> simp
  right_inv p := by
    rcases p with ⟨a, ⟨s, hs⟩⟩
    ext <;> simp

private def eqv2 {G : Type*} [Group G] (S : Finset G) :
    {ab : G × G // ab.1⁻¹ * ab.2 ∈ S} ≃ G × S where
  toFun ab := (ab.1.1, ⟨ab.1.1⁻¹ * ab.1.2, ab.2⟩)
  invFun p := ⟨(p.1, p.1 * p.2.1), by simp [p.2.2]⟩
  left_inv ab := by
    rcases ab with ⟨⟨a, b⟩, h⟩
    ext <;> simp
  right_inv p := by
    rcases p with ⟨a, ⟨s, hs⟩⟩
    ext <;> simp

theorem OMA.solution : type_of% @OMA.S_mo_216030.main := by
  intro α N _
  constructor
  · rw [Fintype.card_congr (eqv1 (smallResidueUnits α N)),
      Fintype.card_prod]
    simp
  · rw [Fintype.card_congr (eqv2 (smallResidueUnits α N)),
      Fintype.card_prod]
    simp
