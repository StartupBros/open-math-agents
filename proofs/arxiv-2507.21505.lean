import OMAStatements.S_arxiv_2507_21505

open OMA.S_arxiv_2507_21505

private lemma rel1 : (PresentedGroup.of 1 : G) * PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹
    = (PresentedGroup.of 0 : G) ^ 2 := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ * (FreeGroup.of 0 ^ 2)⁻¹)
    (by simp [rels])
  simp only [map_mul, map_inv, map_pow] at h
  exact mul_inv_eq_one.mp h

private lemma rel2 : (PresentedGroup.of 2 : G) * PresentedGroup.of 0 * (PresentedGroup.of 2)⁻¹
    = (PresentedGroup.of 1 : G) := by
  have h := PresentedGroup.one_of_mem (rels := rels)
    (x := FreeGroup.of 2 * FreeGroup.of 0 * (FreeGroup.of 2)⁻¹ * (FreeGroup.of 1)⁻¹)
    (by simp [rels])
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

private lemma conjPow (a b : G) (n : ℕ) : a * b ^ n * a⁻¹ = (a * b * a⁻¹) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, ← ih]; group

private lemma key1 (n : ℕ) : (PresentedGroup.of 1 : G) * (PresentedGroup.of 0 : G) ^ n
    * (PresentedGroup.of 1)⁻¹ = (PresentedGroup.of 0 : G) ^ (2 * n) := by
  rw [conjPow, rel1, ← pow_mul]

private lemma key2 (k : ℕ) : (PresentedGroup.of 1 : G) ^ k * (PresentedGroup.of 0 : G)
    * ((PresentedGroup.of 1 : G) ^ k)⁻¹ = (PresentedGroup.of 0 : G) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : (PresentedGroup.of 1 : G) ^ (k + 1) * (PresentedGroup.of 0 : G)
        * ((PresentedGroup.of 1 : G) ^ (k + 1))⁻¹
        = (PresentedGroup.of 1 : G) * ((PresentedGroup.of 1 : G) ^ k * (PresentedGroup.of 0 : G)
          * ((PresentedGroup.of 1 : G) ^ k)⁻¹) * (PresentedGroup.of 1 : G)⁻¹ := by
      rw [pow_succ']; group
    rw [h, ih, key1, show 2 * 2 ^ k = 2 ^ (k + 1) by ring]

private lemma key3 (n : ℕ) : (PresentedGroup.of 2 : G) * (PresentedGroup.of 0 : G) ^ n
    * (PresentedGroup.of 2)⁻¹ = (PresentedGroup.of 1 : G) ^ n := by
  rw [conjPow, rel2]

private lemma key (k : ℕ) : (PresentedGroup.of 0 : G) ^ (2 ^ k)
    = (PresentedGroup.of 2 : G) * (PresentedGroup.of 0 : G) ^ k * (PresentedGroup.of 2 : G)⁻¹
      * (PresentedGroup.of 0 : G) * (PresentedGroup.of 2 : G)
      * ((PresentedGroup.of 0 : G) ^ k)⁻¹ * (PresentedGroup.of 2 : G)⁻¹ := by
  rw [← key2 k, ← key3 k]; group

private def winv : List (Fin 3 × Bool) → List (Fin 3 × Bool)
  | [] => []
  | a :: l => winv l ++ [(a.1, !a.2)]

private lemma winv_length (l : List (Fin 3 × Bool)) : (winv l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [winv, ih]

private lemma letter_neg (a : Fin 3 × Bool) : letter (a.1, !a.2) = (letter a)⁻¹ := by
  obtain ⟨g, b⟩ := a
  cases b <;> simp [letter]

private lemma prod_winv (l : List (Fin 3 × Bool)) :
    ((winv l).map letter).prod = ((l.map letter).prod)⁻¹ := by
  induction l with
  | nil => simp [winv]
  | cons a l ih =>
    simp only [winv, List.map_append, List.prod_append, ih, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, letter_neg, mul_inv_rev]

private lemma letter_t (g : Fin 3) : letter (g, true) = (PresentedGroup.of g : G) := by
  simp [letter]

private lemma letter_f (g : Fin 3) : letter (g, false) = (PresentedGroup.of g : G)⁻¹ := by
  simp [letter]

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_21505.main := by
  intro m
  induction m with
  | zero => exact ⟨[(0, true)], by norm_num, by simp [letter, tower]⟩
  | succ m ih =>
    obtain ⟨l, hl, hp⟩ := ih
    refine ⟨[(2, true)] ++ l ++ [(2, false), (0, true), (2, true)] ++ winv l ++ [(2, false)],
      ?_, ?_⟩
    · have h2 : (2 : ℕ) ^ (m + 1) = 2 * 2 ^ m := by ring
      simp only [List.length_append, List.length_cons, List.length_nil, winv_length]
      rw [h2]
      omega
    · rw [show tower (m + 1) = 2 ^ tower m from rfl, key (tower m)]
      simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, prod_winv, hp, letter_t, letter_f, mul_one]
      group
