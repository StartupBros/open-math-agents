import OMAStatements.S_mo_345324

open OMA.S_mo_345324

-- For each coordinate, one value is taken by at most half of V.
private lemma exists_minority {n : ℕ} (V : Finset (Vertex n)) (i : Fin n) :
    ∃ b : Bool, 2 * (V.filter fun x => x i ≠ b).card ≤ V.card := by
  have h := Finset.card_filter_add_card_filter_not (s := V)
    (fun x : Vertex n => x i ≠ true)
  have h2 : (V.filter fun x : Vertex n => ¬ (x i ≠ true)) = V.filter fun x => x i ≠ false := by
    apply Finset.filter_congr
    intro x _
    cases x i <;> simp
  rw [h2] at h
  by_cases hc : 2 * (V.filter fun x : Vertex n => x i ≠ true).card ≤ V.card
  · exact ⟨true, hc⟩
  · exact ⟨false, by omega⟩

-- The boundary of a coordinate half-space only uses edges in that direction.
private lemma boundary_le {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool)
    (i : Fin n) (b : Bool) :
    boundary V E (V.filter fun x => x i ≠ b) ≤
      ∑ x ∈ V, (V.filter fun y => E x y = true ∧ x i ≠ y i).card := by
  unfold boundary
  calc ∑ x ∈ V.filter (fun x => x i ≠ b),
        ((V \ V.filter fun x => x i ≠ b).filter fun y => E x y = true).card
      ≤ ∑ x ∈ V.filter (fun x => x i ≠ b),
        (V.filter fun y => E x y = true ∧ x i ≠ y i).card := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.card_le_card
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_sdiff] at hx hy ⊢
        refine ⟨hy.1.1, hy.2, ?_⟩
        have hyb : ¬ (y i ≠ b) := fun hne => hy.1.2 ⟨hy.1.1, hne⟩
        rw [not_not] at hyb
        rw [hyb]
        exact hx.2
    _ ≤ ∑ x ∈ V, (V.filter fun y => E x y = true ∧ x i ≠ y i).card := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intros
        exact Nat.zero_le _

-- Every edge is counted in exactly one direction.
private lemma sum_coord {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool)
    (hE : IsCubeSubgraph V E) :
    ∑ i : Fin n, ∑ x ∈ V, (V.filter fun y => E x y = true ∧ x i ≠ y i).card
      = ∑ x ∈ V, degree V E x := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  unfold degree
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hxy : E x y = true
  · have hd := (hE.2 x y hxy).2.2
    unfold OMA.S_mo_345324.hammingDist at hd
    rw [Finset.card_eq_sum_ones, Finset.sum_filter] at hd
    simp only [hxy, true_and, if_true]
    exact hd
  · simp [hxy]

private lemma sum_dist {n : ℕ} (V : Finset (Vertex n)) (m : Vertex n) :
    ∑ i : Fin n, (V.filter fun x => x i ≠ m i).card = ∑ x ∈ V, OMA.S_mo_345324.hammingDist x m := by
  unfold OMA.S_mo_345324.hammingDist
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  exact Finset.sum_comm

-- Hamming balls of fixed radius have polynomial size.
private lemma ball_card {n : ℕ} (hn : 1 ≤ n) (m : Vertex n) (r : ℕ) :
    ((Finset.univ : Finset (Vertex n)).filter fun x => OMA.S_mo_345324.hammingDist x m ≤ r).card
      ≤ (r + 1) * n ^ r := by
  let T : Vertex n → Finset (Fin n) := fun x => Finset.univ.filter fun i => x i ≠ m i
  have hinj : Set.InjOn T
      ((Finset.univ : Finset (Vertex n)).filter fun x => OMA.S_mo_345324.hammingDist x m ≤ r) := by
    intro x _ y _ hxy
    funext i
    have := congrArg (fun s => i ∈ s) hxy
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, eq_iff_iff] at this
    cases hx : x i <;> cases hy : y i <;> cases hm : m i <;> simp_all
  calc _ = (((Finset.univ : Finset (Vertex n)).filter
          fun x => OMA.S_mo_345324.hammingDist x m ≤ r).image T).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.range (r + 1)).biUnion
          fun j => Finset.powersetCard j (Finset.univ : Finset (Fin n))).card := by
        apply Finset.card_le_card
        intro s hs
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨x, hx, rfl⟩ := hs
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨(T x).card, Nat.lt_succ_of_le hx, Finset.subset_univ _, rfl⟩
    _ ≤ ∑ j ∈ Finset.range (r + 1),
          (Finset.powersetCard j (Finset.univ : Finset (Fin n))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range (r + 1), n ^ r := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        have hj' : j ≤ r := by
          rw [Finset.mem_range] at hj
          omega
        calc n.choose j ≤ n ^ j := Nat.choose_le_pow n j
          _ ≤ n ^ r := Nat.pow_le_pow_right hn hj'
    _ = (r + 1) * n ^ r := by simp

-- Exponentials beat polynomials.
private lemma exp_beats_poly (c : ℚ) (hc : 1 < c) (A : ℚ) (k N₀ : ℕ) :
    ∃ n : ℕ, N₀ ≤ n ∧ A * (n : ℚ) ^ k < c ^ n := by
  have hcR : (1 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have ht := tendsto_pow_const_div_const_pow_of_one_lt k hcR
  have hA : (0 : ℝ) < 1 / (|(A : ℝ)| + 1) := by positivity
  have hev := ht.eventually (gt_mem_nhds hA)
  obtain ⟨n, hn⟩ := (hev.and (Filter.eventually_ge_atTop N₀)).exists
  refine ⟨n, hn.2, ?_⟩
  have h1 : (n : ℝ) ^ k / (c : ℝ) ^ n < 1 / (|(A : ℝ)| + 1) := hn.1
  have hcpos : (0 : ℝ) < (c : ℝ) ^ n := pow_pos (by linarith) n
  have habs : (0 : ℝ) < |(A : ℝ)| + 1 := by positivity
  rw [div_lt_div_iff₀ hcpos habs] at h1
  have key : (A : ℝ) * (n : ℝ) ^ k < (c : ℝ) ^ n := by
    have hAabs : (A : ℝ) ≤ |(A : ℝ)| := le_abs_self _
    have hnk : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
    nlinarith
  exact_mod_cast key

-- Core: an h-expander with degree at most D ≤ hK sits mostly in a Hamming ball of radius 2K.
private lemma core {n : ℕ} (V : Finset (Vertex n)) (E : Vertex n → Vertex n → Bool)
    (D K : ℕ) (h : ℚ) (hh : 0 < h) (hDK : (D : ℚ) ≤ h * K) (hE : IsCubeSubgraph V E)
    (hdeg : ∀ x ∈ V, degree V E x ≤ D) (hexp : Expands V E h) :
    ∃ m : Vertex n, V.card ≤
      2 * ((Finset.univ : Finset (Vertex n)).filter fun x => OMA.S_mo_345324.hammingDist x m ≤ 2 * K).card := by
  choose m hm using exists_minority V
  refine ⟨m, ?_⟩
  have hi : ∀ i, h * ((V.filter fun x => x i ≠ m i).card : ℚ) ≤
      ∑ x ∈ V, ((V.filter fun y => E x y = true ∧ x i ≠ y i).card : ℚ) := by
    intro i
    have hb := boundary_le V E i (m i)
    have hb' : (boundary V E (V.filter fun x => x i ≠ m i) : ℚ) ≤
        ∑ x ∈ V, ((V.filter fun y => E x y = true ∧ x i ≠ y i).card : ℚ) := by
      exact_mod_cast hb
    rcases Nat.eq_zero_or_pos (V.filter fun x => x i ≠ m i).card with h0 | hpos
    · rw [h0]
      simp only [Nat.cast_zero, mul_zero]
      exact le_trans (Nat.cast_nonneg _) hb'
    · have := hexp (V.filter fun x => x i ≠ m i)
        (Finset.mem_powerset.mpr (Finset.filter_subset _ _)) hpos (hm i)
      linarith
  have hsum : h * (∑ i, ((V.filter fun x => x i ≠ m i).card : ℚ)) ≤
      ∑ x ∈ V, (degree V E x : ℚ) := by
    rw [Finset.mul_sum]
    calc ∑ i, h * ((V.filter fun x => x i ≠ m i).card : ℚ)
        ≤ ∑ i, ∑ x ∈ V, ((V.filter fun y => E x y = true ∧ x i ≠ y i).card : ℚ) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = ∑ x ∈ V, (degree V E x : ℚ) := by exact_mod_cast sum_coord V E hE
  have hdegsum : ∑ x ∈ V, (degree V E x : ℚ) ≤ V.card * D := by
    have : ∑ x ∈ V, (degree V E x) ≤ V.card * D := by
      calc ∑ x ∈ V, degree V E x ≤ ∑ x ∈ V, D := Finset.sum_le_sum hdeg
        _ = V.card * D := by simp
    exact_mod_cast this
  have hdist : ∑ x ∈ V, OMA.S_mo_345324.hammingDist x m ≤ K * V.card := by
    have heq : (∑ i, ((V.filter fun x => x i ≠ m i).card : ℚ)) =
        ∑ x ∈ V, (OMA.S_mo_345324.hammingDist x m : ℚ) := by
      exact_mod_cast sum_dist V m
    have h1 : h * (∑ x ∈ V, (OMA.S_mo_345324.hammingDist x m : ℚ)) ≤ h * ((K : ℚ) * V.card) := by
      rw [← heq]
      have hN : (0 : ℚ) ≤ V.card := Nat.cast_nonneg _
      nlinarith
    have h2 := le_of_mul_le_mul_left h1 hh
    exact_mod_cast h2
  have hsplit := Finset.card_filter_add_card_filter_not (s := V)
    (fun x => OMA.S_mo_345324.hammingDist x m ≤ 2 * K)
  have hbad : (2 * K + 1) * (V.filter fun x => ¬ OMA.S_mo_345324.hammingDist x m ≤ 2 * K).card
      ≤ K * V.card := by
    calc (2 * K + 1) * (V.filter fun x => ¬ OMA.S_mo_345324.hammingDist x m ≤ 2 * K).card
        = ∑ x ∈ V.filter (fun x => ¬ OMA.S_mo_345324.hammingDist x m ≤ 2 * K), (2 * K + 1) := by
          simp [mul_comm]
      _ ≤ ∑ x ∈ V.filter (fun x => ¬ OMA.S_mo_345324.hammingDist x m ≤ 2 * K), OMA.S_mo_345324.hammingDist x m := by
          apply Finset.sum_le_sum
          intro x hx
          simp only [Finset.mem_filter] at hx
          omega
      _ ≤ ∑ x ∈ V, OMA.S_mo_345324.hammingDist x m :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Nat.zero_le _)
      _ ≤ K * V.card := hdist
  have hBsub : (V.filter fun x => OMA.S_mo_345324.hammingDist x m ≤ 2 * K).card ≤
      ((Finset.univ : Finset (Vertex n)).filter fun x => OMA.S_mo_345324.hammingDist x m ≤ 2 * K).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  have h2bad : 2 * (V.filter fun x => ¬ OMA.S_mo_345324.hammingDist x m ≤ 2 * K).card ≤ V.card := by
    by_contra hcon
    have hlt : (2 * K + 1) * V.card <
        (2 * K + 1) * (2 * (V.filter fun x => ¬ OMA.S_mo_345324.hammingDist x m ≤ 2 * K).card) :=
      Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_le hcon) (by omega)
    nlinarith
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345324.main) := by
  rintro ⟨D, h, c, hh, hc, N₀, H⟩
  obtain ⟨K, hK⟩ := exists_nat_ge ((D : ℚ) / h)
  have hDK : (D : ℚ) ≤ h * K := by
    rw [div_le_iff₀ hh] at hK
    linarith
  obtain ⟨n, hn, hlt⟩ := exp_beats_poly c hc (2 * (2 * (K : ℚ) + 1)) (2 * K) (max N₀ 1)
  obtain ⟨V, E, hE, hcard, hdeg, hexp⟩ := H n (le_trans (le_max_left _ _) hn)
  obtain ⟨m, hm⟩ := core V E D K h hh hDK hE hdeg hexp
  have hball := ball_card (le_trans (le_max_right _ _) hn) m (2 * K)
  have h3 : V.card ≤ 2 * ((2 * K + 1) * n ^ (2 * K)) := le_trans hm (Nat.mul_le_mul_left 2 hball)
  have h4 : (V.card : ℚ) ≤ 2 * ((2 * (K : ℚ) + 1) * (n : ℚ) ^ (2 * K)) := by exact_mod_cast h3
  linarith
