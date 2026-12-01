import OMAStatements.S_mo_232216

open OMA.S_mo_232216


private lemma ker_add_ker {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (h : A * B = 0) :
    N ≤ Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) +
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' B)) := by
  have h1 : LinearMap.range (Matrix.toLin' B) ≤ LinearMap.ker (Matrix.toLin' A) := by
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, ← Matrix.toLin'_mul, h]
    simp
  have h2 := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' B)
  have h3 := Submodule.finrank_mono h1
  rw [Module.finrank_fin_fun] at h2
  omega

private lemma ker_le_small {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) {r : ℝ} (hr : 0 < r) :
    Module.finrank ℂ (LinearMap.ker (Matrix.toLin' A)) ≤ smallCount A r := by
  simp only [smallCount]
  apply Submodule.finrank_mono
  rw [← Module.End.eigenspace_zero]
  exact le_iSup (fun z : {w : ℂ // ‖w‖ < r} => Module.End.eigenspace (Matrix.toLin' A) z.val)
    ⟨0, by simpa using hr⟩

private lemma sum_sq {n m : ℕ} (u : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hsq : ∀ i, u i * u i = 1) (hanti : ∀ i j, i ≠ j → u i * u j = -(u j * u i)) :
    (∑ i, u i) * (∑ i, u i) + (∑ i, u i) * (∑ i, u i) =
      ∑ _i : Fin m, (2 : Matrix (Fin n) (Fin n) ℂ) := by
  have e1 : (∑ i, u i) * (∑ i, u i) = ∑ i, ∑ j, u i * u j := Finset.sum_mul_sum _ _ _ _
  have e2 : (∑ i, ∑ j, u i * u j) = ∑ i, ∑ j, u j * u i := Finset.sum_comm
  rw [e1]
  nth_rewrite 2 [e2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
  · rw [hsq]; exact one_add_one_eq_two
  · intro j _ hji
    rw [hanti i j (Ne.symm hji)]
    simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma sgn_rel {n m : ℕ} (X : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hsq : ∀ i, X i * X i = 1) (hanti : ∀ i j, i ≠ j → X i * X j = -(X j * X i))
    (b : Fin m → Bool) :
    (∀ i, (if b i = true then X i else -X i) * (if b i = true then X i else -X i) = 1) ∧
    (∀ i j, i ≠ j → (if b i = true then X i else -X i) * (if b j = true then X j else -X j) =
      -((if b j = true then X j else -X j) * (if b i = true then X i else -X i))) := by
  constructor
  · intro i; split_ifs <;> simp [hsq]
  · intro i j hij; split_ifs <;> simp [hanti i j hij]

private lemma prod_zero {n m : ℕ} (X Y : Fin m → Matrix (Fin n) (Fin n) ℂ)
    (hXs : ∀ i, X i * X i = 1) (hXa : ∀ i j, i ≠ j → X i * X j = -(X j * X i))
    (hYs : ∀ i, Y i * Y i = 1) (hYa : ∀ i j, i ≠ j → Y i * Y j = -(Y j * Y i))
    (hXY : ∀ i j, X i * Y j = Y j * X i) (b c : Fin m → Bool) :
    ((∑ i, if b i = true then X i else -X i) + ∑ j, if c j = true then Y j else -Y j) *
    ((∑ i, if b i = true then X i else -X i) - ∑ j, if c j = true then Y j else -Y j) = 0 := by
  have hX := sgn_rel X hXs hXa b
  have hY := sgn_rel Y hYs hYa c
  have h1 := sum_sq _ hX.1 hX.2
  have h2 := sum_sq _ hY.1 hY.2
  set S := ∑ i, if b i = true then X i else -X i with hS
  set T := ∑ j, if c j = true then Y j else -Y j with hT
  have hST : S * T = T * S := by
    refine (Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_).eq
    have hc : Commute (X i) (Y j) := hXY i j
    split_ifs
    · exact hc
    · exact hc.neg_right
    · exact hc.neg_left
    · exact hc.neg_left.neg_right
  have hSS : S * S = T * T := by
    have : (2:ℂ) • (S * S) = (2:ℂ) • (T * T) := by rw [two_smul, two_smul, h1, h2]
    exact smul_right_injective _ two_ne_zero this
  rw [add_mul, mul_sub, mul_sub, hSS, hST]
  abel

private lemma spec_of_sq {N : ℕ} (hN : 0 < N) (A : Matrix (Fin N) (Fin N) ℂ) (hA : A * A = 1) :
    ∀ z ∈ spectrum ℂ A, (1:ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
  intro z hz
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 : z ^ 2 ∈ spectrum ℂ (A ^ 2) := spectrum.pow_image_subset A 2 ⟨z, hz, rfl⟩
  rw [pow_two A, hA, spectrum.one_eq] at h1
  have h2 : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, Set.mem_singleton_iff.mp h1, norm_one]
  constructor <;> nlinarith [norm_nonneg z]

private lemma exists_gens : ∀ m : ℕ, ∃ n : ℕ, 0 < n ∧ ∃ G : Fin m → Matrix (Fin n) (Fin n) ℂ,
    (∀ i, (G i).IsHermitian) ∧ (∀ i, G i * G i = 1) ∧
      (∀ i j, i ≠ j → G i * G j = -(G j * G i)) := by
  intro m
  induction m with
  | zero => exact ⟨1, one_pos, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨n, hn, G, hh, hsq, hanti⟩ := ih
    let e := Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := n) (n := n))
    let B : Fin m → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ :=
      fun i => Matrix.fromBlocks (G i) 0 0 (-G i)
    let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := Matrix.fromBlocks 0 1 1 0
    let H : Fin (m + 1) → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fun i => Fin.cases C B i
    have hH : ∀ i, (H i).IsHermitian := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [H, Fin.cases_zero, C]
        exact Matrix.IsHermitian.fromBlocks (Matrix.isHermitian_zero) (by simp)
          (Matrix.isHermitian_zero)
      · simp only [H, Fin.cases_succ, B]
        exact Matrix.IsHermitian.fromBlocks (hh i) (by simp) (hh i).neg
    have hBs : ∀ i, B i * B i = 1 := by
      intro i; simp [B, Matrix.fromBlocks_multiply, hsq]
    have hCs : C * C = 1 := by simp [C, Matrix.fromBlocks_multiply]
    have hBa : ∀ i j, i ≠ j → B i * B j = -(B j * B i) := by
      intro i j hij; simp [B, Matrix.fromBlocks_multiply, hanti i j hij, Matrix.fromBlocks_neg]
    have hBC : ∀ i, B i * C = -(C * B i) := by
      intro i; simp [B, C, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
    have hHs : ∀ i, H i * H i = 1 := by
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [H] using hCs
      · simpa [H] using hBs i
    have hHa : ∀ i j, i ≠ j → H i * H j = -(H j * H i) := by
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          simp only [H, Fin.cases_zero, Fin.cases_succ]
          rw [hBC j, neg_neg]
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [H, Fin.cases_zero, Fin.cases_succ]
          exact hBC i
        | succ j =>
          simp only [H, Fin.cases_succ]
          exact hBa i j (fun h => hij (by rw [h]))
    refine ⟨n + n, by omega, fun i => e (H i), ?_, ?_, ?_⟩
    · intro i
      simp only [e, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
      exact (hH i).submatrix _
    · intro i
      rw [← map_mul, hHs, map_one]
    · intro i j hij
      rw [← map_mul, ← map_mul, hHa i j hij, map_neg]

private lemma neg_kron {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (-P) Q =
      -(Matrix.kroneckerMap (fun x1 x2 => x1 * x2) P Q) := by
  ext i j; simp [Matrix.kroneckerMap_apply]

private lemma kron_neg {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.kroneckerMap (fun x1 x2 => x1 * x2) P (-Q) =
      -(Matrix.kroneckerMap (fun x1 x2 => x1 * x2) P Q) := by
  ext i j; simp [Matrix.kroneckerMap_apply]

private lemma herm_kron {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ) (hP : P.IsHermitian)
    (hQ : Q.IsHermitian) : (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) P Q).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_kronecker, hP.eq, hQ.eq]

private lemma ncard_half {K : ℕ} (T : Set (Fin K → Bool)) (f : (Fin K → Bool) → (Fin K → Bool))
    (hf : Function.Injective f) (hT : ∀ s ∈ T, f s ∉ T) : T.ncard * 2 ≤ 2 ^ K := by
  have h1 : T.ncard ≤ Tᶜ.ncard := by
    rw [← Set.ncard_image_of_injective T hf]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro _ ⟨s, hs, rfl⟩
    exact hT s hs
  have h2 : T.ncard + Tᶜ.ncard = 2 ^ K := by
    rw [Set.ncard_add_ncard_compl]; simp [Nat.card_eq_fintype_card]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_232216.main) := by
  intro h
  obtain ⟨δ', hδ', k₀, hk⟩ := h 1 one_pos (1/4) (1/4) (by norm_num) (by norm_num)
  obtain ⟨n, hn, G, hGh, hGs, hGa⟩ := exists_gens (k₀ + 1)
  have hnn : 0 < n * n := Nat.mul_pos hn hn
  let e := Matrix.reindexAlgEquiv ℂ ℂ (finProdFinEquiv (m := n) (n := n))
  let X : Fin (k₀ + 1) → Matrix (Fin (n * n)) (Fin (n * n)) ℂ :=
    fun i => e (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (G i) 1)
  let Y : Fin (k₀ + 1) → Matrix (Fin (n * n)) (Fin (n * n)) ℂ :=
    fun j => e (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) 1 (G j))
  have hXs : ∀ i, X i * X i = 1 := by
    intro i
    simp only [X]
    rw [← map_mul, ← Matrix.mul_kronecker_mul, hGs, mul_one, Matrix.one_kronecker_one, map_one]
  have hYs : ∀ i, Y i * Y i = 1 := by
    intro i
    simp only [Y]
    rw [← map_mul, ← Matrix.mul_kronecker_mul, hGs, mul_one, Matrix.one_kronecker_one, map_one]
  have hXa : ∀ i j, i ≠ j → X i * X j = -(X j * X i) := by
    intro i j hij
    simp only [X]
    rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hGa i j hij,
      neg_kron, map_neg]
  have hYa : ∀ i j, i ≠ j → Y i * Y j = -(Y j * Y i) := by
    intro i j hij
    simp only [Y]
    rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hGa i j hij,
      kron_neg, map_neg]
  have hXY : ∀ i j, X i * Y j = Y j * X i := by
    intro i j
    simp only [X, Y]
    rw [← map_mul, ← map_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [mul_one, one_mul]
  have hXh : ∀ i, (X i).IsHermitian := by
    intro i
    simp only [X, e, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
    exact (herm_kron _ _ (hGh i) Matrix.isHermitian_one).submatrix _
  have hYh : ∀ i, (Y i).IsHermitian := by
    intro i
    simp only [Y, e, Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
    exact (herm_kron _ _ Matrix.isHermitian_one (hGh i)).submatrix _
  let M : Fin (k₀ + 1 + (k₀ + 1)) → Matrix (Fin (n * n)) (Fin (n * n)) ℂ :=
    fun i => Fin.addCases (motive := fun _ => Matrix (Fin (n * n)) (Fin (n * n)) ℂ) X Y i
  have hall : ∀ P : Matrix (Fin (n * n)) (Fin (n * n)) ℂ → Prop, (∀ a, P (X a)) →
      (∀ b, P (Y b)) → ∀ i, P (M i) := by
    intro P hPX hPY i
    refine Fin.addCases (motive := fun i => P (M i)) (fun a => ?_) (fun b => ?_) i
    · simp only [M, Fin.addCases_left]; exact hPX a
    · simp only [M, Fin.addCases_right]; exact hPY b
  have hherm : ∀ i, (M i).IsHermitian := hall _ hXh hYh
  have hspec : ∀ i, ∀ z ∈ spectrum ℂ (M i), (1:ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1 :=
    hall (fun A => ∀ z ∈ spectrum ℂ A, (1:ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 1)
      (fun a => spec_of_sq hnn _ (hXs a)) (fun b => spec_of_sq hnn _ (hYs b))
  let f : (Fin (k₀ + 1 + (k₀ + 1)) → Bool) → (Fin (k₀ + 1 + (k₀ + 1)) → Bool) :=
    fun s i => if (i : ℕ) < k₀ + 1 then s i else !s i
  have hff : ∀ s, f (f s) = s := by
    intro s; funext i; simp only [f]; split_ifs <;> simp
  have hfinj : Function.Injective f := Function.LeftInverse.injective hff
  have hsplit : ∀ s : Fin (k₀ + 1 + (k₀ + 1)) → Bool,
      (∑ i, if s i = true then M i else -M i) =
        (∑ a, if s (Fin.castAdd (k₀ + 1) a) = true then X a else -X a) +
          ∑ b, if s (Fin.natAdd (k₀ + 1) b) = true then Y b else -Y b := by
    intro s
    rw [Fin.sum_univ_add]
    simp only [M, Fin.addCases_left, Fin.addCases_right]
  have hsplit' : ∀ s : Fin (k₀ + 1 + (k₀ + 1)) → Bool,
      (∑ i, if f s i = true then M i else -M i) =
        (∑ a, if s (Fin.castAdd (k₀ + 1) a) = true then X a else -X a) -
          ∑ b, if s (Fin.natAdd (k₀ + 1) b) = true then Y b else -Y b := by
    intro s
    rw [Fin.sum_univ_add, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl (fun a _ => ?_)
      have ha : ((Fin.castAdd (k₀ + 1) a : Fin (k₀ + 1 + (k₀ + 1))) : ℕ) < k₀ + 1 := a.isLt
      simp only [f, M, Fin.addCases_left, if_pos ha]
    · refine Finset.sum_congr rfl (fun b _ => ?_)
      have hb : ¬ ((Fin.natAdd (k₀ + 1) b : Fin (k₀ + 1 + (k₀ + 1))) : ℕ) < k₀ + 1 := by
        rw [Fin.coe_natAdd]; omega
      simp only [f, M, Fin.addCases_right, if_neg hb]
      cases s (Fin.natAdd (k₀ + 1) b) <;> simp
  have hzero : ∀ s, signedSum M s * signedSum M (f s) = 0 := by
    intro s
    unfold signedSum
    rw [hsplit s, hsplit' s, smul_mul_smul_comm, prod_zero X Y hXs hXa hYs hYa hXY _ _, smul_zero]
  have hcount := hk (k₀ + 1 + (k₀ + 1)) (by omega) (by omega) (n * n) hnn M hherm hspec
  have hhalf := ncard_half
    {s : Fin (k₀ + 1 + (k₀ + 1)) → Bool |
      (smallCount (signedSum M s) δ' : ℝ) ≤ (1/4 : ℝ) * ((n * n : ℕ) : ℝ)} f hfinj (by
      intro s hs hfs
      simp only [Set.mem_setOf_eq] at hs hfs
      have hk1 := ker_add_ker _ _ (hzero s)
      have hk2 := ker_le_small (signedSum M s) hδ'
      have hk3 := ker_le_small (signedSum M (f s)) hδ'
      have h4 : n * n ≤ smallCount (signedSum M s) δ' + smallCount (signedSum M (f s)) δ' := by
        omega
      have h5 : ((n * n : ℕ) : ℝ) ≤
          (smallCount (signedSum M s) δ' : ℝ) + (smallCount (signedSum M (f s)) δ' : ℝ) := by
        exact_mod_cast h4
      have h6 : (0 : ℝ) < ((n * n : ℕ) : ℝ) := by exact_mod_cast hnn
      linarith)
  have h7 : (({s : Fin (k₀ + 1 + (k₀ + 1)) → Bool |
      (smallCount (signedSum M s) δ' : ℝ) ≤ (1/4 : ℝ) * ((n * n : ℕ) : ℝ)} :
        Set (Fin (k₀ + 1 + (k₀ + 1)) → Bool)).ncard : ℝ) * 2 ≤ 2 ^ (k₀ + 1 + (k₀ + 1)) := by
    exact_mod_cast hhalf
  have h8 : (0 : ℝ) < 2 ^ (k₀ + 1 + (k₀ + 1)) := by positivity
  linarith
