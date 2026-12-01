import OMAStatements.S_mo_201564

open OMA.S_mo_201564

theorem OMA.solution : type_of% @OMA.S_mo_201564.main := by
  intro x hx M
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 - M) hx
  refine ⟨n + 1, Nat.succ_ne_zero n, ?_⟩
  have h1 : x ^ n ≤ x ^ (n + 1) := pow_le_pow_right₀ hx.le (Nat.le_succ n)
  rw [pow_zero]
  linarith
