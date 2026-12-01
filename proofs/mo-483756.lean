import OMAStatements.S_mo_483756
import Mathlib

open OMA.S_mo_483756

open Polynomial NumberField

/-! The field `K4 = ℚ[X]/(X^4 - 2)` is not Galois over `ℚ`, has the inert prime `5`, and its
inert primes are exactly the primes `p` with `p % 8 = 5`. -/

private lemma irr_quartic (F : Type) [Field F] (h2 : ¬ IsSquare (2 : F))
    (hm2 : ¬ IsSquare (-2 : F)) : Irreducible (X ^ 4 - C 2 : F[X]) := by
  have hmon : (X ^ 4 - C 2 : F[X]).Monic := monic_X_pow_sub_C _ (by norm_num)
  have hdeg : (X ^ 4 - C 2 : F[X]).natDegree = 4 := natDegree_X_pow_sub_C
  rw [hmon.irreducible_iff_natDegree']
  refine ⟨fun h1 => ?_, fun f g hf hg hfg hdg => ?_⟩
  · have := congrArg natDegree h1
    rw [hdeg, natDegree_one] at this
    norm_num at this
  · rw [hdeg] at hdg
    have hsum : f.natDegree + g.natDegree = 4 := by
      rw [← hf.natDegree_mul hg, hfg, hdeg]
    have hroot : ∀ x : F, g.eval x = 0 → False := by
      intro x hx
      have := congrArg (eval x) hfg
      simp only [eval_mul, hx, mul_zero, eval_sub, eval_pow, eval_X, eval_C] at this
      exact h2 ⟨x ^ 2, by linear_combination this⟩
    simp only [Finset.mem_Ioc] at hdg
    have hg12 : g.natDegree = 1 ∨ g.natDegree = 2 := by omega
    rcases hg12 with h1 | h2'
    · obtain ⟨c, hc⟩ : ∃ c, g = X + C c := ⟨_, hg.eq_X_add_C h1⟩
      apply hroot (-c)
      rw [hc]
      simp
    · have hf2 : f.natDegree = 2 := by omega
      obtain ⟨a1, a0, ef⟩ : ∃ a1 a0 : F, f = X ^ 2 + C a1 * X + C a0 := by
        refine ⟨f.coeff 1, f.coeff 0, ?_⟩
        conv_lhs => rw [hf.as_sum, hf2]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
          zero_add]
        ring
      obtain ⟨c1, c0, eg⟩ : ∃ c1 c0 : F, g = X ^ 2 + C c1 * X + C c0 := by
        refine ⟨g.coeff 1, g.coeff 0, ?_⟩
        conv_lhs => rw [hg.as_sum, h2']
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one,
          zero_add]
        ring
      rw [ef, eg] at hfg
      have hexp : (X ^ 2 + C a1 * X + C a0) * (X ^ 2 + C c1 * X + C c0) =
          X ^ 4 + C (a1 + c1) * X ^ 3 + C (a0 + a1 * c1 + c0) * X ^ 2 +
            C (a1 * c0 + a0 * c1) * X + C (a0 * c0) := by
        simp only [map_add, map_mul]
        ring
      rw [hexp] at hfg
      have e3 : a1 + c1 = 0 := by
        have h := congrArg (coeff · 3) hfg
        simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
          coeff_C] at h
        norm_num at h
        exact h
      have e2 : a0 + a1 * c1 + c0 = 0 := by
        have h := congrArg (coeff · 2) hfg
        simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
          coeff_C] at h
        norm_num at h
        exact h
      have e1 : a1 * c0 + a0 * c1 = 0 := by
        have h := congrArg (coeff · 1) hfg
        simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X,
          coeff_C] at h
        norm_num at h
        exact h
      have e0 : a0 * c0 = -2 := by
        simpa [coeff_X_pow, coeff_X, coeff_C] using congrArg (coeff · 0) hfg
      have hu : a1 * (c0 - a0) = 0 := by linear_combination e1 - a0 * e3
      rcases mul_eq_zero.mp hu with ha | ha
      · exact h2 ⟨a0, by linear_combination e0 - a0 * e2 + a0 * c1 * ha⟩
      · exact hm2 ⟨a0, by linear_combination a0 * ha - e0⟩

private lemma f4_irr : Irreducible (X ^ 4 - C 2 : ℚ[X]) := by
  apply irr_quartic
  · rintro ⟨r, hr⟩
    apply irrational_sqrt_two
    refine ⟨|r|, ?_⟩
    rw [Rat.cast_abs, ← Real.sqrt_mul_self_eq_abs, ← Rat.cast_mul, ← hr]
    norm_num
  · rintro ⟨r, hr⟩
    nlinarith [mul_self_nonneg r]

private instance f4_fact : Fact (Irreducible (X ^ 4 - C 2 : ℚ[X])) := ⟨f4_irr⟩

private abbrev K4 := AdjoinRoot (X ^ 4 - C 2 : ℚ[X])

private noncomputable abbrev rt : K4 := AdjoinRoot.root (X ^ 4 - C 2 : ℚ[X])

private lemma root4 : rt ^ 4 = 2 := by
  have h := AdjoinRoot.eval₂_root (X ^ 4 - C 2 : ℚ[X])
  rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] at h
  rw [h]
  exact map_ofNat _ 2

private lemma rt_int : IsIntegral ℤ rt :=
  ⟨X ^ 4 - C 2, monic_X_pow_sub_C _ (by norm_num), by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, root4, map_ofNat (algebraMap ℤ K4) 2, sub_self]⟩

private noncomputable abbrev th : 𝓞 K4 := ⟨rt, rt_int⟩

private lemma th_coe : algebraMap (𝓞 K4) K4 th = rt := rfl

private lemma th4 : th ^ 4 = 2 := by
  apply RingOfIntegers.ext
  show algebraMap (𝓞 K4) K4 (th ^ 4) = algebraMap (𝓞 K4) K4 2
  rw [map_pow, th_coe, root4, map_ofNat (algebraMap (𝓞 K4) K4) 2]

/-! ### Traces -/

private noncomputable def pb4 := AdjoinRoot.powerBasis f4_irr.ne_zero

private lemma pb4_dim : pb4.dim = 4 := by
  simp [pb4]

private noncomputable def b4 := pb4.basis.reindex (finCongr pb4_dim)

private lemma b4_apply (i : Fin 4) : b4 i = rt ^ (i : ℕ) := by
  rw [b4, Module.Basis.reindex_apply, PowerBasis.coe_basis]
  rfl

private lemma tr_eq (x : K4) : Algebra.trace ℚ K4 x = ∑ i : Fin 4, b4.repr (x * b4 i) i := by
  have h := Algebra.trace_eq_matrix_trace b4 x
  rw [Matrix.trace] at h
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul] at h
  convert h using 3
  all_goals rfl

private lemma repr_pow (n : ℕ) (hn : n < 8) (j : Fin 4) :
    b4.repr (rt ^ n) j = if n = (j : ℕ) then 1 else if n = (j : ℕ) + 4 then 2 else 0 := by
  have hj := j.isLt
  rcases Nat.lt_or_ge n 4 with h | h
  · have e : rt ^ n = b4 ⟨n, h⟩ := by rw [b4_apply]
    rw [e, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  · have e : rt ^ n = (2 : ℚ) • b4 ⟨n - 4, by omega⟩ := by
      rw [b4_apply, two_smul, ← two_mul, ← root4, ← pow_add]
      congr 1
      show n = 4 + (n - 4)
      omega
    rw [e, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | (exfalso; omega) | simp

private lemma diag_pow (k : ℕ) (hk : k < 4) (j : Fin 4) :
    b4.repr (rt ^ k * b4 j) j = if k = 0 then 1 else 0 := by
  have hj := j.isLt
  rw [b4_apply, ← pow_add, repr_pow _ (by omega)]
  split_ifs <;> first | rfl | (exfalso; omega)

private lemma tr_pow (k : ℕ) (hk : k < 4) :
    Algebra.trace ℚ K4 (rt ^ k) = if k = 0 then 4 else 0 := by
  rw [tr_eq]
  simp only [diag_pow k hk]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  split_ifs <;> norm_num

private lemma trace_int (x : 𝓞 K4) :
    ∃ z : ℤ, Algebra.trace ℚ K4 (algebraMap (𝓞 K4) K4 x) = z := by
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := ℚ) (RingOfIntegers.isIntegral_coe x))
  exact ⟨z, by rw [← hz]; simp⟩

/-! ### Non-inert primes -/

private lemma key_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b : ℤ) :
    th ^ 2 + (a : 𝓞 K4) * th + (b : 𝓞 K4) ∉ Ideal.span {(p : 𝓞 K4)} := by
  intro hmem
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp hmem
  have hyK : algebraMap (𝓞 K4) K4 y * (p : K4) = rt ^ 2 + (a : K4) * rt + (b : K4) := by
    have := congrArg (algebraMap (𝓞 K4) K4) hy
    simp only [map_mul, map_natCast, map_add, map_pow, map_intCast, th_coe] at this
    exact this
  obtain ⟨z, hz⟩ := trace_int (th ^ 2 * y)
  have e : (p : ℚ) • algebraMap (𝓞 K4) K4 (th ^ 2 * y) =
      (2 : ℚ) • (rt ^ 0) + (a : ℚ) • rt ^ 3 + (b : ℚ) • rt ^ 2 := by
    simp only [Algebra.smul_def, map_natCast, map_intCast, map_ofNat, pow_zero, mul_one, map_mul,
      map_pow, th_coe]
    linear_combination (rt ^ 2) * hyK + root4
  have := congrArg (Algebra.trace ℚ K4) e
  simp only [map_smul, map_add, hz, tr_pow 0 (by norm_num), tr_pow 3 (by norm_num),
    tr_pow 2 (by norm_num)] at this
  norm_num at this
  have h8 : (p : ℤ) * z = 8 := by exact_mod_cast this
  have hdvd : p ∣ 8 := by
    have : (p : ℤ) ∣ 8 := ⟨z, h8.symm⟩
    exact_mod_cast this
  have : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 by norm_num; exact hdvd)
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)

private lemma not_two : ¬ (Ideal.span {((2 : ℕ) : 𝓞 K4)}).IsPrime := by
  intro hP
  have h4 : th ^ 4 ∈ Ideal.span {((2 : ℕ) : 𝓞 K4)} := by
    rw [th4, Nat.cast_ofNat]
    exact Ideal.mem_span_singleton_self _
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.mp (hP.mem_of_pow_mem 4 h4)
  have hyK : algebraMap (𝓞 K4) K4 y * 2 = rt := by
    have := congrArg (algebraMap (𝓞 K4) K4) hy
    rw [map_mul, map_natCast, th_coe, Nat.cast_ofNat] at this
    exact this
  obtain ⟨z, hz⟩ := trace_int (y ^ 4)
  have r4 := root4
  rw [← hyK] at r4
  have e : (16 : ℚ) • algebraMap (𝓞 K4) K4 (y ^ 4) = (2 : ℚ) • rt ^ 0 := by
    simp only [Algebra.smul_def, map_ofNat, map_pow, pow_zero, mul_one]
    linear_combination r4
  have := congrArg (Algebra.trace ℚ K4) e
  simp only [map_smul, hz, tr_pow 0 (by norm_num)] at this
  norm_num at this
  have h8 : 16 * z = 8 := by exact_mod_cast this
  omega

private lemma not_prime_of_factor (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (a b a' b' : ℤ)
    (h0 : (p : ℤ) ∣ 2 + b * b') (h3 : (p : ℤ) ∣ a + a') (h2 : (p : ℤ) ∣ b + b' + a * a')
    (h1 : (p : ℤ) ∣ a * b' + a' * b) :
    ¬ (Ideal.span {(p : 𝓞 K4)}).IsPrime := by
  intro hP
  obtain ⟨k0, hk0⟩ := h0
  obtain ⟨k3, hk3⟩ := h3
  obtain ⟨k2, hk2⟩ := h2
  obtain ⟨k1, hk1⟩ := h1
  have c0 := congrArg (Int.cast : ℤ → 𝓞 K4) hk0
  have c3 := congrArg (Int.cast : ℤ → 𝓞 K4) hk3
  have c2 := congrArg (Int.cast : ℤ → 𝓞 K4) hk2
  have c1 := congrArg (Int.cast : ℤ → 𝓞 K4) hk1
  push_cast at c0 c3 c2 c1
  have hmem : (th ^ 2 + (a : 𝓞 K4) * th + (b : 𝓞 K4)) *
      (th ^ 2 + (a' : 𝓞 K4) * th + (b' : 𝓞 K4)) ∈ Ideal.span {(p : 𝓞 K4)} := by
    rw [Ideal.mem_span_singleton']
    refine ⟨(k0 : 𝓞 K4) + (k3 : 𝓞 K4) * th ^ 3 + (k2 : 𝓞 K4) * th ^ 2 + (k1 : 𝓞 K4) * th, ?_⟩
    linear_combination (-1 : 𝓞 K4) * th4 - c0 - th ^ 3 * c3 - th ^ 2 * c2 - th * c1
  rcases hP.mem_or_mem hmem with h | h
  · exact key_odd p hp hp2 a b h
  · exact key_odd p hp hp2 a' b' h

private lemma val_cast {p : ℕ} [Fact p.Prime] (r : ZMod p) : ((r.val : ℤ) : ZMod p) = r := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

private lemma zdvd {p : ℕ} (x : ℤ) (h : (x : ZMod p) = 0) : (p : ℤ) ∣ x :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp h

private lemma two_ne {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : (p : ℤ) ∣ 2 := zdvd 2 (by exact_mod_cast h)
  have : p ∣ 2 := by exact_mod_cast h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this)

private lemma mod_of_inert (p : ℕ) (hp : p.Prime)
    (h : (Ideal.span ({(p : 𝓞 K4)} : Set (𝓞 K4))).IsPrime) : p % 8 = 5 := by
  have := Fact.mk hp
  by_contra h5
  rcases hp.eq_two_or_odd with rfl | hodd
  · exact not_two h
  have hp2 : p ≠ 2 := by omega
  have hcases : (p % 8 = 1 ∨ p % 8 = 7) ∨ p % 8 = 3 := by omega
  rcases hcases with h17 | h3
  · obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr h17
    set n : ℤ := (r.val : ℤ) with hn
    have hdvd : (p : ℤ) ∣ 2 - n * n := zdvd _ (by
      push_cast
      rw [hn, val_cast, ← hr, sub_self])
    exact not_prime_of_factor p hp hp2 0 (-n) 0 n (by convert hdvd using 1; ring)
      ⟨0, by ring⟩ ⟨0, by ring⟩ ⟨0, by ring⟩ h
  · obtain ⟨c, hc⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr (Or.inr h3)
    have h2 := two_ne hp2
    have hc0 : c ≠ 0 := by
      rintro rfl
      apply h2
      linear_combination -hc
    have h2c : (2 * c : ZMod p) ≠ 0 := mul_ne_zero h2 hc0
    have hodd2 : Odd (p / 2) := by rw [Nat.odd_iff]; omega
    obtain ⟨c', e, hc', he⟩ : ∃ c' e : ZMod p, -2 = c' * c' ∧ 2 * c' = e * e := by
      rcases ZMod.pow_div_two_eq_neg_one_or_one p h2c with hpos | hneg
      · obtain ⟨e, he⟩ := (ZMod.euler_criterion p h2c).mpr hpos
        exact ⟨c, e, hc, he⟩
      · have hm : (-(2 * c) : ZMod p) ≠ 0 := neg_ne_zero.mpr h2c
        have : (-(2 * c) : ZMod p) ^ (p / 2) = 1 := by
          rw [neg_pow, hneg, hodd2.neg_one_pow]
          ring
        obtain ⟨e, he⟩ := (ZMod.euler_criterion p hm).mpr this
        exact ⟨-c, e, by rw [hc]; ring, by rw [← he]; ring⟩
    set nc : ℤ := (c'.val : ℤ) with hnc
    set ee : ℤ := (e.val : ℤ) with hee
    have d0 : (p : ℤ) ∣ 2 + nc * nc := zdvd _ (by
      push_cast
      rw [hnc, val_cast, ← hc']
      ring)
    have d2 : (p : ℤ) ∣ nc + nc + ee * -ee := zdvd _ (by
      push_cast
      rw [hnc, hee, val_cast, val_cast]
      linear_combination he)
    exact not_prime_of_factor p hp hp2 ee nc (-ee) nc d0 ⟨0, by ring⟩ d2 ⟨0, by ring⟩ h

/-! ### Inert primes -/

private lemma finrank4 : Module.finrank ℤ (𝓞 K4) = 4 := by
  rw [RingOfIntegers.rank]
  have h := (AdjoinRoot.powerBasis f4_irr.ne_zero).finrank
  rw [AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C] at h
  convert h

private lemma card_quot (p : ℕ) :
    Nat.card (𝓞 K4 ⧸ Ideal.span {(p : 𝓞 K4)}) = p ^ 4 := by
  have h := Ideal.absNorm_span_singleton (p : 𝓞 K4)
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h
  rw [h, show (p : 𝓞 K4) = algebraMap ℤ (𝓞 K4) (p : ℤ) by simp, Algebra.norm_algebraMap,
    finrank4]
  simp

private lemma inert_of_mod (p : ℕ) (hp : p.Prime) (h5 : p % 8 = 5) :
    (Ideal.span ({(p : 𝓞 K4)} : Set (𝓞 K4))).IsPrime := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by omega
  have hirr : Irreducible (X ^ 4 - C 2 : (ZMod p)[X]) := by
    apply irr_quartic
    · rw [ZMod.exists_sq_eq_two_iff hp2]; omega
    · rw [ZMod.exists_sq_eq_neg_two_iff hp2]; omega
  have : Fact (Irreducible (X ^ 4 - C 2 : (ZMod p)[X])) := ⟨hirr⟩
  set I := Ideal.span ({(p : 𝓞 K4)} : Set (𝓞 K4)) with hI
  have hcard : Nat.card (𝓞 K4 ⧸ I) = p ^ 4 := card_quot p
  have : Finite (𝓞 K4 ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero 4 hp.ne_zero)
  have : Nontrivial (𝓞 K4 ⧸ I) := by
    rw [← Finite.one_lt_card_iff_nontrivial, hcard]
    exact Nat.one_lt_pow (by norm_num) hp.one_lt
  have : CharP (𝓞 K4 ⧸ I) p := by
    rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (Ideal.Quotient.mk I),
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  let φ : AdjoinRoot (X ^ 4 - C 2 : (ZMod p)[X]) →+* 𝓞 K4 ⧸ I :=
    AdjoinRoot.lift (ZMod.castHom (dvd_refl p) _) (Ideal.Quotient.mk I th) (by
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, ← map_pow, th4, map_ofNat (Ideal.Quotient.mk I) 2,
        map_ofNat (ZMod.castHom (dvd_refl p) (𝓞 K4 ⧸ I)) 2, sub_self])
  have hinj : Function.Injective φ := φ.injective
  have hcardF : Nat.card (AdjoinRoot (X ^ 4 - C 2 : (ZMod p)[X])) = p ^ 4 := by
    rw [Nat.card_congr (AdjoinRoot.powerBasis hirr.ne_zero).basis.equivFun.toEquiv, Nat.card_fun]
    simp
  have hbij : Function.Bijective φ :=
    hinj.bijective_of_nat_card_le (by rw [hcard, hcardF])
  let e := RingEquiv.ofBijective φ hbij
  have : IsDomain (𝓞 K4 ⧸ I) := Function.Injective.isDomain e.symm e.symm.injective
  exact (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance

/-! ### Not Galois -/

private lemma not_galois (inst : Algebra ℚ K4) : ¬ @IsGalois ℚ _ K4 _ inst := by
  intro hG
  have hs := hG.to_normal.splits rt
  have hmin : minpoly ℚ rt = X ^ 4 - C 2 :=
    (minpoly.eq_of_irreducible_of_monic f4_irr (by simp [root4])
      (monic_X_pow_sub_C _ (by norm_num))).symm
  have hmap : (X ^ 4 - C 2 : ℚ[X]).map (algebraMap ℚ K4) =
      (X ^ 2 + C (rt ^ 2)) * (X ^ 2 - C (rt ^ 2)) := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, map_ofNat (algebraMap ℚ K4) 2,
      ← root4]
    simp only [map_pow]
    ring
  rw [hmin, hmap] at hs
  have hs2 : Splits (X ^ 2 + C (rt ^ 2)) :=
    hs.of_dvd ((monic_X_pow_add_C _ two_ne_zero).mul (monic_X_pow_sub_C _ two_ne_zero)).ne_zero
      (dvd_mul_right _ _)
  obtain ⟨y, hy⟩ := hs2.exists_eval_eq_zero (by rw [degree_X_pow_add_C (by norm_num)]; norm_num)
  simp only [eval_add, eval_pow, eval_X, eval_C] at hy
  have hr4 : (Real.sqrt (Real.sqrt 2)) ^ 4 = 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by norm_num)]
  let φ : K4 →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) (Real.sqrt (Real.sqrt 2)) (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hr4, map_ofNat (algebraMap ℚ ℝ) 2, sub_self])
  have h1 := congrArg φ hy
  rw [map_add, map_pow, map_pow, map_zero] at h1
  have h2 : φ rt = Real.sqrt (Real.sqrt 2) := by simp [φ]
  rw [h2, Real.sq_sqrt (Real.sqrt_nonneg _)] at h1
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [sq_nonneg (φ y)]

private lemma zmod8_iff (p : ℕ) : (p : ZMod 8) ∈ ({5} : Set (ZMod 8)) ↔ p % 8 = 5 := by
  rw [Set.mem_singleton_iff, ← ZMod.natCast_mod]
  have : p % 8 < 8 := Nat.mod_lt _ (by norm_num)
  generalize p % 8 = r at *
  interval_cases r <;> decide

theorem OMA.solution : type_of% @OMA.S_mo_483756.main := by
  intro h
  have h' := h K4
  simp only at h'
  have hG := (h' ⟨5, by norm_num, inert_of_mod 5 (by norm_num) (by norm_num)⟩
    ⟨8, by norm_num, {5}, fun p hp => by
      rw [zmod8_iff]
      exact ⟨mod_of_inert p hp, inert_of_mod p hp⟩⟩).1
  exact not_galois _ hG
