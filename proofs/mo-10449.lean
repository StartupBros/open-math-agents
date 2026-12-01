import OMAStatements.S_mo_10449

open OMA.S_mo_10449

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_10449.main := by
  intro A B _ _ _ _ _ _
  have hfin : Finite B := Module.finite_of_finite A
  have hft : Fintype B := Fintype.ofFinite B
  classical
  have hm : (∏ b : B, (X - C b)).Monic :=
    monic_prod_of_monic _ _ (fun b _ => monic_X_sub_C b)
  have hnd : (∏ b : B, (X - C b)).natDegree = Fintype.card B := by
    rw [natDegree_prod_of_monic _ _ (fun b _ => monic_X_sub_C b)]
    simp
  refine ⟨(∏ b : B, (X - C b)) + 1, ?_, ?_⟩
  · apply hm.add_of_left
    rw [degree_one, degree_eq_natDegree hm.ne_zero, hnd]
    exact_mod_cast Fintype.card_pos
  · intro b
    have h0 : eval b (∏ c : B, (X - C c)) = 0 := by
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
    rw [eval_add, h0, eval_one, zero_add]
    exact one_ne_zero
