import OMAStatements.S_mo_123122

open OMA.S_mo_123122
open Polynomial

private lemma comp_sq_eq_expand (p : ℚ[X]) : p.comp (X ^ 2) = expand ℚ 2 p := by
  rw [Polynomial.comp, coe_expand]

private lemma even_odd_split (g : ℚ[X]) :
    ∃ a b : ℚ[X], g = a.comp (X ^ 2) + X * b.comp (X ^ 2) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a1, b1, h1⟩ := hp
    obtain ⟨a2, b2, h2⟩ := hq
    refine ⟨a1 + a2, b1 + b2, ?_⟩
    rw [h1, h2, add_comp, add_comp]
    ring
  | monomial n c =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · refine ⟨monomial m c, 0, ?_⟩
      simp [← C_mul_X_pow_eq_monomial, mul_comp, pow_mul]
    · refine ⟨0, monomial m c, ?_⟩
      simp [← C_mul_X_pow_eq_monomial, mul_comp, pow_mul, pow_succ]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_123122.main := by
  intro f
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, rfl⟩ := even_odd_split g
    refine ⟨a, b, ?_⟩
    have hneg : ((-X : ℚ[X]) ^ 2) = X ^ 2 := by ring
    have key : f.comp (X ^ 2) = (a ^ 2 - X * b ^ 2).comp (X ^ 2) := by
      rw [hg]
      simp only [add_comp, mul_comp, X_comp, comp_assoc, pow_comp, sub_comp, hneg]
      ring
    rw [comp_sq_eq_expand, comp_sq_eq_expand] at key
    exact expand_injective (by norm_num) key
  · rintro ⟨a, b, rfl⟩
    refine ⟨a.comp (X ^ 2) + X * b.comp (X ^ 2), ?_⟩
    have hneg : ((-X : ℚ[X]) ^ 2) = X ^ 2 := by ring
    simp only [add_comp, mul_comp, X_comp, comp_assoc, pow_comp, sub_comp, hneg]
    ring
