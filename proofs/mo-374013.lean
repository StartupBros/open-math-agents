import OMAStatements.S_mo_374013

open OMA.S_mo_374013

open IsLocalRing

private lemma art_aux {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (j : ℕ) :
    IsArtinianRing (R ⧸ (maximalIdeal R) ^ (j + 1)) := by
  have hne : (maximalIdeal R) ^ (j + 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (Ideal.pow_le_self (by omega))
  have : Nontrivial (R ⧸ (maximalIdeal R) ^ (j + 1)) := Ideal.Quotient.nontrivial_iff.2 hne
  have : IsNoetherianRing (R ⧸ (maximalIdeal R) ^ (j + 1)) := inferInstance
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  intro Q hQ
  have hP : (Q.comap (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1)))).IsPrime := Ideal.comap_isPrime _ _
  have h1 : (maximalIdeal R) ^ (j + 1) ≤ Q.comap (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1))) := by
    intro x hx
    simp [Ideal.Quotient.eq_zero_iff_mem.2 hx]
  have h2 : maximalIdeal R ≤ Q.comap (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1))) :=
    (hP.pow_le_iff (by omega)).1 h1
  have h3 : Q.comap (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1))) = maximalIdeal R :=
    ((maximalIdeal.isMaximal R).eq_of_le hP.ne_top h2).symm
  have : (Q.comap (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1)))).IsMaximal := by
    rw [h3]; exact maximalIdeal.isMaximal R
  refine ⟨⟨hQ.ne_top, fun J hJ => ?_⟩⟩
  obtain ⟨x, hxJ, hxQ⟩ := Set.exists_of_ssubset hJ
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hlt : maximalIdeal R < J.comap (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1))) := by
    refine lt_of_eq_of_lt h3.symm ?_
    refine lt_of_le_of_ne (Ideal.comap_mono hJ.le) ?_
    intro e
    apply hxQ
    have : a ∈ J.comap (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1))) := hxJ
    rw [← e] at this
    exact this
  have h4 : J.comap (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1))) = ⊤ :=
    (maximalIdeal.isMaximal R).out.2 _ hlt
  have h5 : (1 : R) ∈ J.comap (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1))) := by
    rw [h4]; trivial
  exact (Ideal.eq_top_iff_one _).2 (by simpa using h5)

private lemma stab {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (I : ℕ → Ideal R)
    (hI : Antitone I) (j : ℕ) :
    ∃ N, ∀ n, N ≤ n → I n ⊔ (maximalIdeal R) ^ (j + 1) = I N ⊔ (maximalIdeal R) ^ (j + 1) := by
  have := art_aux (R := R) j
  let f : ℕ → Ideal (R ⧸ (maximalIdeal R) ^ (j + 1)) := fun n => (I n).map (Ideal.Quotient.mk _)
  have hf : Antitone f := fun a b h => Ideal.map_mono (hI h)
  obtain ⟨N, hN⟩ := WellFoundedLT.antitone_chain_condition hf
  have key : ∀ k, Ideal.comap (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1)))
      (Ideal.map (Ideal.Quotient.mk ((maximalIdeal R) ^ (j + 1))) (I k))
      = I k ⊔ (maximalIdeal R) ^ (j + 1) := by
    intro k
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker]
  refine ⟨N, fun n hn => ?_⟩
  rw [← key n, ← key N]
  exact congrArg _ (hN n hn).symm

private def TT {R : Type*} [CommRing R] [IsLocalRing R] (I : ℕ → Ideal R) (j : ℕ) : Ideal R :=
  ⨅ n, I n ⊔ (maximalIdeal R) ^ j

private lemma TT_anti {R : Type*} [CommRing R] [IsLocalRing R] (I : ℕ → Ideal R) {i j : ℕ}
    (h : i ≤ j) : TT I j ≤ TT I i :=
  iInf_mono fun n => sup_le_sup_left (Ideal.pow_le_pow_right h) _

private lemma pow_le_TT {R : Type*} [CommRing R] [IsLocalRing R] (I : ℕ → Ideal R) (i : ℕ) :
    (maximalIdeal R) ^ i ≤ TT I i := le_iInf fun n => le_sup_right

private lemma exists_le_TT {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : ℕ → Ideal R) (hI : Antitone I) (j : ℕ) : ∃ N, I N ≤ TT I (j + 1) := by
  obtain ⟨N, hN⟩ := stab I hI j
  refine ⟨N, le_iInf fun n => ?_⟩
  rcases le_total N n with h | h
  · rw [hN n h]; exact le_sup_left
  · exact le_sup_of_le_left (hI h)

private lemma TT_step {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : ℕ → Ideal R) (hI : Antitone I) (j : ℕ) :
    TT I j ≤ TT I (j + 1) ⊔ (maximalIdeal R) ^ j := by
  obtain ⟨N, hN⟩ := exists_le_TT I hI j
  exact (iInf_le _ N).trans (sup_le_sup_right hN _)

private lemma krull_aux {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (J : Ideal R) (hJ : J ≠ ⊤) (y : R) (h : ∀ j, y ∈ J ⊔ (maximalIdeal R) ^ j) : y ∈ J := by
  have : Nontrivial (R ⧸ J) := Ideal.Quotient.nontrivial_iff.2 hJ
  have : IsLocalRing (R ⧸ J) := IsLocalRing.of_surjective' (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective
  have hm : Ideal.map (Ideal.Quotient.mk J) (maximalIdeal R) ≠ ⊤ := by
    intro h1
    have h2 : (1 : R ⧸ J) ∈ Ideal.map (Ideal.Quotient.mk J) (maximalIdeal R) := by
      rw [h1]; trivial
    rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at h2
    obtain ⟨a, ha, ha1⟩ := h2
    have h3 : a - 1 ∈ J := by
      rw [← Ideal.Quotient.eq]; simpa using ha1
    have h4 : a - 1 ∈ maximalIdeal R := le_maximalIdeal hJ h3
    have h5 : (1 : R) ∈ maximalIdeal R := by
      have := Ideal.sub_mem _ ha h4
      simpa using this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 h5)
  have hK := Ideal.iInf_pow_eq_bot_of_isLocalRing (I := Ideal.map (Ideal.Quotient.mk J)
    (maximalIdeal R)) hm
  have : Ideal.Quotient.mk J y ∈ ⨅ i : ℕ, (Ideal.map (Ideal.Quotient.mk J) (maximalIdeal R)) ^ i := by
    rw [Submodule.mem_iInf]
    intro i
    rw [← Ideal.map_pow, Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (h i)
    refine ⟨b, hb, ?_⟩
    rw [← hab, map_add, (Ideal.Quotient.eq_zero_iff_mem.2 ha), zero_add]
  rw [hK] at this
  exact Ideal.Quotient.eq_zero_iff_mem.1 this

private lemma approx {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsAdicComplete (maximalIdeal R) R] (I : ℕ → Ideal R) (hI : Antitone I) (hJ : ∀ n, I n ≠ ⊤)
    (j : ℕ) (z : R) (hz : z ∈ TT I j) : ∃ y, (∀ n, y ∈ I n) ∧ z - y ∈ (maximalIdeal R) ^ j := by
  have step : ∀ i x, ∃ x', x ∈ TT I i → (x' ∈ TT I (i + 1) ∧ x - x' ∈ (maximalIdeal R) ^ i) := by
    intro i x
    by_cases hx : x ∈ TT I i
    · obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 (TT_step I hI i hx)
      refine ⟨a, fun _ => ⟨ha, ?_⟩⟩
      have : x - a = b := by rw [← hab]; ring
      rw [this]; exact hb
    · exact ⟨x, fun h => absurd h hx⟩
  choose g hg using step
  let f : ℕ → R := fun n => Nat.rec z (fun n x => g (j + n) x) n
  have hfs : ∀ n, f (n + 1) = g (j + n) (f n) := fun n => rfl
  have hmem : ∀ n, f n ∈ TT I (j + n) := by
    intro n
    induction n with
    | zero => exact hz
    | succ n ih => rw [hfs]; exact (hg _ _ ih).1
  have hdiff : ∀ n, f n - f (n + 1) ∈ (maximalIdeal R) ^ (j + n) := fun n => by
    rw [hfs]; exact (hg _ _ (hmem n)).2
  have hcau : ∀ a b, a ≤ b → f a - f b ∈ (maximalIdeal R) ^ (j + a) := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have := Ideal.add_mem _ ih (Ideal.pow_le_pow_right (by omega : j + a ≤ j + b) (hdiff b))
      rwa [sub_add_sub_cancel] at this
  have hU : ∀ a, ((maximalIdeal R) ^ a • ⊤ : Submodule R R) = (maximalIdeal R) ^ a := by
    intro a; rw [smul_eq_mul, Ideal.mul_top]
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal R) (M := R) inferInstance (f := f)
    (fun {a b} (hab : a ≤ b) => by
      rw [SModEq.sub_mem, hU]
      exact Ideal.pow_le_pow_right (by omega) (hcau a b hab))
  have hL' : ∀ i, f i - L ∈ (maximalIdeal R) ^ i := fun i => by
    have := SModEq.sub_mem.1 (hL i)
    rwa [hU] at this
  have hLmem : ∀ i, L ∈ TT I i := fun i => by
    have h2 : f i ∈ TT I i := TT_anti I (by omega) (hmem i)
    have : L = f i - (f i - L) := by ring
    rw [this]; exact Ideal.sub_mem _ h2 (pow_le_TT I i (hL' i))
  have hLI : ∀ n, L ∈ I n := fun n =>
    krull_aux (I n) (hJ n) L (fun i => by have := hLmem i; unfold TT at this; exact Ideal.mem_iInf.1 this n)
  refine ⟨L, hLI, ?_⟩
  have h1 := hcau 0 j (Nat.zero_le _)
  have h2 := hL' j
  have := Ideal.add_mem _ h1 h2
  rw [sub_add_sub_cancel] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_374013.main := by
  intro R _ _ _ _ I hI hproper hm k
  rcases k with _ | j
  · simp
  · obtain ⟨N, hN⟩ := exists_le_TT I hI j
    refine ⟨N, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := approx I hI hproper (j + 1) x (hN hx)
    have : x = (x - y) + y := by ring
    rw [this]
    exact Submodule.add_mem_sup hxy (Ideal.mem_iInf.2 hy)
