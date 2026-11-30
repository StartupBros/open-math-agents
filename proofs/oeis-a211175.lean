import OMAStatements.S_oeis_a211175

open OMA.S_oeis_a211175

private lemma prime_dvd_sq_add_one {p k : ℕ} (hp : p.Prime) (hd : p ∣ k ^ 2 + 1) :
    p = 2 ∨ p % 4 = 1 := by
  haveI := Fact.mk hp
  have h0 : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hsq : ((k : ZMod p)) ^ 2 = -1 := by
    push_cast at h0
    linear_combination h0
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  rcases hp.eq_two_or_odd with h2 | h2
  · exact Or.inl h2
  · right
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a211175.main := by
  intro hfin
  have hne : primeIndices.Nonempty := ⟨1, by norm_num [primeIndices]⟩
  have hbdd : BddAbove primeIndices := hfin.bddAbove
  have hgr : IsGreatest primeIndices (sSup primeIndices) :=
    ⟨Nat.sSup_mem hne hbdd, fun x hx => le_csSup hbdd hx⟩
  refine ⟨sSup primeIndices, hgr, ?_⟩
  set last := sSup primeIndices with hlast
  have hcomp : ∀ k, last < k → ¬ (k ^ 2 + 1).Prime := by
    intro k hk hpr
    have := hgr.2 (show k ∈ primeIndices from hpr)
    omega
  ext p
  constructor
  · rintro ⟨hp, k, hk1, _, _, hd⟩
    rcases prime_dvd_sq_add_one hp hd with h | h
    · exact Or.inl h
    · exact Or.inr ⟨hp, h⟩
  · rintro (h | ⟨hp, h4⟩)
    · subst h
      refine ⟨Nat.prime_two, 2 * last + 3, by omega, WithTop.coe_lt_top _, hcomp _ (by omega), ?_⟩
      exact ⟨2 * last ^ 2 + 6 * last + 5, by ring⟩
    · haveI := Fact.mk hp
      obtain ⟨y, hy⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (show p % 4 ≠ 3 by omega)
      have hp1 : 1 ≤ p := hp.one_lt.le
      refine ⟨hp, y.val + p * (last + 1), ?_, WithTop.coe_lt_top _, hcomp _ ?_, ?_⟩
      · nlinarith
      · nlinarith
      · rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_self, ZMod.natCast_zmod_val]
        linear_combination -hy
