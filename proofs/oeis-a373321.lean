import OMAStatements.S_oeis_a373321

open OMA.S_oeis_a373321

private lemma three_sum_le : ∀ m < 1000, ∀ b : Bool, (threeDigits m b).sum ≤ 401 := by
  decide +kernel

private lemma small_case : ∀ n < 1000, 0 < n →
    ((∃ i ≤ (threeDigits n true).length,
        Nat.dist ((threeDigits n true).take i).sum ((threeDigits n true).drop i).sum = n)
      ↔ n ∈ listed) := by
  decide +kernel

private lemma dist_le_sum (l : List ℕ) (i : ℕ) : Nat.dist (l.take i).sum (l.drop i).sum ≤ l.sum := by
  have := List.sum_take_add_sum_drop l i
  unfold Nat.dist
  omega

private lemma letters_sum_le (s : String) : (letters s).sum ≤ 26 * s.length := by
  unfold letters
  have h := List.sum_le_card_nsmul (s.toList.map fun c => min 26 (c.toNat - 64)) 26
    (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨c, _, rfl⟩ := hx
      exact min_le_left _ _)
  rw [List.length_map, String.length_toList, smul_eq_mul] at h
  omega

private lemma spelling_zero (scale : ℕ → String) (k : ℕ) : spelling scale 0 k = [] := by
  rw [spelling, if_pos rfl]

private lemma group0 (scale : ℕ → String) (m : ℕ) (h : m ≠ 0) :
    group scale m 0 = threeDigits m true := by
  unfold group
  rw [if_neg h]

private lemma group1 (scale : ℕ → String) (m : ℕ) (h : m ≠ 0) :
    group scale m 1 = (if m = 1 then [] else threeDigits m false) ++ mille := by
  unfold group
  rw [if_neg h]

private lemma group2 (scale : ℕ → String) (m k : ℕ) (h : m ≠ 0) :
    group scale m (k + 2) = threeDigits m true ++ letters (scale (k + 2)) ++
      (if m = 1 then [] else [19]) := by
  unfold group
  rw [if_neg h]

private lemma groupz (scale : ℕ → String) (k : ℕ) : group scale 0 k = [] := by
  unfold group
  rw [if_pos rfl]

private lemma group0_le (scale : ℕ → String) (m : ℕ) (hm : m < 1000) :
    (group scale m 0).sum ≤ 401 := by
  by_cases h0 : m = 0
  · rw [h0, groupz]
    simp
  · rw [group0 scale m h0]
    exact three_sum_le m hm true

private lemma group1_le (scale : ℕ → String) (m : ℕ) (hm : m < 1000) :
    (group scale m 1).sum ≤ 456 := by
  by_cases h0 : m = 0
  · rw [h0, groupz]
    simp
  · rw [group1 scale m h0, List.sum_append]
    have := three_sum_le m hm false
    have hmille : mille.sum = 51 := by decide
    by_cases h1 : m = 1
    · rw [if_pos h1, hmille]
      simp
    · rw [if_neg h1, hmille]
      omega

private lemma group_sum_le (scale : ℕ → String) (hscale : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1))
    (m k : ℕ) (hm : m < 1000) : (group scale m k).sum ≤ 1020 * (k + 1) := by
  match k with
  | 0 =>
    have := group0_le scale m hm
    omega
  | 1 =>
    have := group1_le scale m hm
    omega
  | k + 2 =>
    by_cases h0 : m = 0
    · rw [h0, groupz]
      simp
    · rw [group2 scale m k h0, List.sum_append, List.sum_append]
      have h1 := three_sum_le m hm true
      have h2 := letters_sum_le (scale (k + 2))
      have h3 := hscale (k + 2) (by omega)
      have h4 : (if m = 1 then ([] : List ℕ) else [19]).sum ≤ 19 := by
        by_cases h : m = 1
        · rw [if_pos h]
          simp
        · rw [if_neg h]
          simp
      nlinarith

private lemma spelling_sum_le (scale : ℕ → String)
    (hscale : ∀ k ≥ 2, (scale k).length ≤ 20 * (k + 1)) :
    ∀ n k, (spelling scale n k).sum ≤ 1020 * (k + 1) + 2 * (k + 2) * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k
  rw [spelling]
  split_ifs with h0
  · simp
  · rw [List.sum_append]
    have hg := group_sum_le scale hscale (n % 1000) k (Nat.mod_lt _ (by norm_num))
    by_cases hn : n < 1000
    · have : n / 1000 = 0 := by omega
      rw [this, spelling_zero]
      simp only [List.sum_nil, zero_add]
      nlinarith
    · have hq := ih (n / 1000) (by omega) (k + 1)
      have hq1 : 1 ≤ n / 1000 := by omega
      have hq2 : 1000 * (n / 1000) ≤ n := Nat.mul_div_le n 1000
      nlinarith

private lemma listed_lt : ∀ x ∈ listed, x < 1000 := by
  decide

private lemma not_listed (n : ℕ) (hn : 1000 ≤ n) : n ∉ listed := by
  intro h
  have := listed_lt n h
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a373321.main := by
  intro scale hscale n hn
  by_cases h1000 : n < 1000
  · have hsp : spelling scale n 0 = threeDigits n true := by
      rw [spelling, if_neg (by omega)]
      have : n / 1000 = 0 := by omega
      rw [this, spelling_zero, List.nil_append]
      rw [Nat.mod_eq_of_lt h1000, group0 scale n (by omega)]
    rw [hsp]
    exact small_case n h1000 hn
  · push_neg at h1000
    have hsum : (spelling scale n 0).sum < n := by
      rw [spelling, if_neg (by omega), List.sum_append]
      have hg0 := group_sum_le scale hscale (n % 1000) 0 (Nat.mod_lt _ (by norm_num))
      rw [spelling, if_neg (by omega), List.sum_append]
      have hg1 := group_sum_le scale hscale (n / 1000 % 1000) 1 (Nat.mod_lt _ (by norm_num))
      by_cases hM : n < 1000000
      · have : n / 1000 / 1000 = 0 := by omega
        rw [this, spelling_zero]
        simp only [List.sum_nil, zero_add]
        have hg0' := group0_le scale (n % 1000) (Nat.mod_lt _ (by norm_num))
        have hg1' := group1_le scale (n / 1000 % 1000) (Nat.mod_lt _ (by norm_num))
        omega
      · push_neg at hM
        have hs := spelling_sum_le scale hscale (n / 1000 / 1000) 2
        have hq1 : 1 ≤ n / 1000 / 1000 := by omega
        have hq2 : 1000000 * (n / 1000 / 1000) ≤ n := by omega
        nlinarith
    constructor
    · rintro ⟨i, _, hi⟩
      have := dist_le_sum (spelling scale n 0) i
      omega
    · intro h
      exact absurd h (not_listed n h1000)
