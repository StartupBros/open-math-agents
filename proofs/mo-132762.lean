import OMAStatements.S_mo_132762

open OMA.S_mo_132762

private lemma eval_aeval_poly {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (c : Fin n → Polynomial ℂ)
    (s : ℂ) : (MvPolynomial.aeval c f).eval s = MvPolynomial.eval (fun i => (c i).eval s) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private lemma poly_zero_of_roots (P : Polynomial ℂ) (h : ∀ s : ℂ, s ≠ 0 → P.eval s = 0) :
    P = 0 := by
  apply Polynomial.eq_zero_of_infinite_isRoot
  apply Set.Infinite.mono _ ((Set.finite_singleton (0 : ℂ)).infinite_compl)
  intro s hs
  exact h s hs

private lemma const_of_no_roots (P : Polynomial ℂ) (h : ∀ s, P.eval s ≠ 0) (s : ℂ) :
    P.eval s = P.eval 0 := by
  by_cases hd : P.degree = 0
  · rw [Polynomial.eq_C_of_degree_eq_zero hd]
    simp
  · obtain ⟨x, hx⟩ := IsAlgClosed.exists_root P hd
    exact absurd hx (h x)

private lemma easy_imp {n : ℕ} (o : Set (Fin n) → Prop) (f : MvPolynomial (Fin n) ℂ)
    (hf : ∀ x : Fin n → ℂ, MvPolynomial.eval x f = 0 ↔ o {i | x i = 0}) :
    (∀ T, o T) ∨ ∃ S : Set (Fin n), ∀ T, (o T ↔ (S ∩ T).Nonempty) := by
  classical
  have mono : ∀ T T', o T → T ⊆ T' → o T' := by
    intro T T' hT hTT'
    let c : Fin n → Polynomial ℂ := fun k =>
      if k ∈ T then 0 else if k ∈ T' then Polynomial.X else 1
    have hP : MvPolynomial.aeval c f = 0 := by
      apply poly_zero_of_roots
      intro s hs
      rw [eval_aeval_poly, hf]
      convert hT using 1
      ext k
      simp only [Set.mem_setOf_eq, c]
      split_ifs <;> simp_all
    have := hf (fun k => (c k).eval 0)
    rw [← eval_aeval_poly, hP, Polynomial.eval_zero] at this
    have h2 := this.mp rfl
    convert h2 using 1
    ext k
    simp only [Set.mem_setOf_eq, c]
    split_ifs with h1 h2 <;> simp_all
    exact hTT' h1
  by_cases h0 : o ∅
  · left
    have hF : f * ∏ i, MvPolynomial.X i = 0 := by
      apply MvPolynomial.funext
      intro x
      simp only [map_mul, map_prod, MvPolynomial.eval_X, map_zero]
      by_cases hx : ∀ i, x i ≠ 0
      · have : MvPolynomial.eval x f = 0 := (hf x).mpr (by
          convert h0
          ext i
          simp [hx i])
        rw [this, zero_mul]
      · push_neg at hx
        obtain ⟨i, hi⟩ := hx
        rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
    have hprod : (∏ i, MvPolynomial.X i : MvPolynomial (Fin n) ℂ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => MvPolynomial.X_ne_zero i)
    have hf0 : f = 0 := (mul_eq_zero.mp hF).resolve_right hprod
    intro T
    have := (hf (fun k => if k ∈ T then 0 else 1)).mp (by rw [hf0, map_zero])
    convert this using 1
    ext k
    simp only [Set.mem_setOf_eq]
    split_ifs <;> simp_all
  · right
    refine ⟨{i | o {i}}, fun T => ⟨fun hT => ?_, fun ⟨i, hiS, hiT⟩ =>
      mono {i} T hiS (Set.singleton_subset_iff.mpr hiT)⟩⟩
    suffices H : ∀ k, ∀ T : Set (Fin n), T.ncard = k → o T → ∃ i ∈ T, o {i} by
      obtain ⟨i, hiT, hi⟩ := H _ T rfl hT
      exact ⟨i, hi, hiT⟩
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro T hk hT
    by_cases hdrop : ∃ j ∈ T, o (T \ {j})
    · obtain ⟨j, hj, hoj⟩ := hdrop
      have hlt : (T \ {j}).ncard < k := hk ▸ Set.ncard_diff_singleton_lt_of_mem hj (Set.toFinite T)
      obtain ⟨i, hi, hoi⟩ := ih _ hlt (T \ {j}) rfl hoj
      exact ⟨i, hi.1, hoi⟩
    push_neg at hdrop
    have hne : T.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      rintro rfl
      exact h0 hT
    obtain ⟨i, hi⟩ := hne
    by_cases hsing : ∀ j ∈ T, j = i
    · have : T = {i} := by
        ext j
        simp only [Set.mem_singleton_iff]
        constructor
        · exact hsing j
        · rintro rfl; exact hi
      exact ⟨i, hi, this ▸ hT⟩
    push_neg at hsing
    obtain ⟨j, hj, hji⟩ := hsing
    exfalso
    let y : ℂ → ℂ → Fin n → ℂ := fun a s k =>
      if k = i then a else if k = j then s else if k ∈ T then 0 else 1
    have hne0 : ∀ a s, a ≠ 0 → MvPolynomial.eval (y a s) f ≠ 0 := by
      intro a s ha h
      have := (hf _).mp h
      refine hdrop i hi (mono _ _ this ?_)
      intro k hk
      simp only [Set.mem_setOf_eq, y] at hk
      simp only [Set.mem_diff, Set.mem_singleton_iff]
      split_ifs at hk with h1 h2 h3 <;> simp_all
    have hconst : ∀ a, a ≠ 0 → MvPolynomial.eval (y a 1) f = MvPolynomial.eval (y a 0) f := by
      intro a ha
      let c : Fin n → Polynomial ℂ := fun k =>
        if k = i then Polynomial.C a else if k = j then Polynomial.X else if k ∈ T then 0 else 1
      have hy : ∀ s, (fun k => (c k).eval s) = y a s := by
        intro s
        funext k
        simp only [c, y]
        split_ifs <;> simp
      have h1 := const_of_no_roots (MvPolynomial.aeval c f)
        (fun s => by rw [eval_aeval_poly, hy]; exact hne0 a s ha) 1
      rw [eval_aeval_poly, eval_aeval_poly, hy, hy] at h1
      exact h1
    let d1 : Fin n → Polynomial ℂ := fun k =>
      if k = i then Polynomial.X else if k = j then 1 else if k ∈ T then 0 else 1
    let d0 : Fin n → Polynomial ℂ := fun k =>
      if k = i then Polynomial.X else if k = j then 0 else if k ∈ T then 0 else 1
    have e1 : ∀ a, (fun k => (d1 k).eval a) = y a 1 := by
      intro a
      funext k
      simp only [d1, y]
      split_ifs <;> simp
    have e0 : ∀ a, (fun k => (d0 k).eval a) = y a 0 := by
      intro a
      funext k
      simp only [d0, y]
      split_ifs <;> simp
    have hR : MvPolynomial.aeval d1 f - MvPolynomial.aeval d0 f = 0 := by
      apply poly_zero_of_roots
      intro a ha
      rw [Polynomial.eval_sub, eval_aeval_poly, eval_aeval_poly, e1, e0, hconst a ha, sub_self]
    have := congrArg (Polynomial.eval 0) hR
    rw [Polynomial.eval_sub, eval_aeval_poly, eval_aeval_poly, e1, e0, Polynomial.eval_zero,
      sub_eq_zero] at this
    have hz : MvPolynomial.eval (y 0 0) f = 0 := by
      rw [hf]
      convert hT using 1
      ext k
      simp only [Set.mem_setOf_eq, y]
      split_ifs with h1 h2 h3 <;> simp_all
    have hnz : MvPolynomial.eval (y 0 1) f ≠ 0 := by
      intro h
      have := (hf _).mp h
      refine hdrop j hj (mono _ _ this ?_)
      intro k hk
      simp only [Set.mem_setOf_eq, y] at hk
      simp only [Set.mem_diff, Set.mem_singleton_iff]
      split_ifs at hk with h1 h2 h3 <;> simp_all
      exact fun h => hji h.symm
    exact hnz (this.trans hz)

theorem OMA.solution : type_of% @OMA.S_mo_132762.main := by
  intro n _ o
  constructor
  · intro he
    obtain ⟨f, hf⟩ := he ℂ ⊥ Ideal.isPrime_bot
    exact easy_imp o f (fun x => by simpa using hf x)
  · rintro (hall | ⟨S, hS⟩) B _ p hp
    · refine ⟨0, fun x => ?_⟩
      simp only [map_zero, p.zero_mem, true_iff]
      exact hall _
    · classical
      refine ⟨∏ i ∈ S.toFinset, MvPolynomial.X i, fun x => ?_⟩
      rw [map_prod]
      simp only [MvPolynomial.eval_X]
      rw [hS, Ideal.IsPrime.prod_mem_iff]
      simp only [Set.mem_toFinset]
      constructor
      · rintro ⟨i, hiS, hip⟩
        exact ⟨i, hiS, hip⟩
      · rintro ⟨i, hiS, hip⟩
        exact ⟨i, hiS, hip⟩
