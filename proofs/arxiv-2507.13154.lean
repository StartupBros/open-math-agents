import OMAStatements.S_arxiv_2507_13154

open OMA.S_arxiv_2507_13154
open MeasureTheory

private lemma odd_bij (A : Type*) [AddCommGroup A] [Fintype A] (h : Odd (Fintype.card A)) :
    Function.Bijective (fun x : A => x + x) := by
  rw [← Finite.injective_iff_bijective]
  intro x y hxy
  have h1 : (x - y) + (x - y) = 0 := by
    simp only at hxy
    rw [sub_add_sub_comm, hxy]; simp
  have h2 : (2 : ℕ) • (x - y) = 0 := by rw [two_nsmul]; exact h1
  have h3 : addOrderOf (x - y) ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero h2
  have h4 : addOrderOf (x - y) ∣ Fintype.card A := addOrderOf_dvd_card
  have hc : Nat.Coprime 2 (Fintype.card A) := (Nat.coprime_two_left).mpr h
  have h5 : addOrderOf (x - y) ∣ Nat.gcd 2 (Fintype.card A) := Nat.dvd_gcd h3 h4
  rw [hc] at h5
  have h6 : addOrderOf (x - y) = 1 := Nat.dvd_one.mp h5
  have h7 := addOrderOf_nsmul_eq_zero (x - y)
  rw [h6, one_nsmul] at h7
  exact sub_eq_zero.mp h7

theorem OMA.solution : type_of% @OMA.S_arxiv_2507_13154.main := by
  intro A _ _ _ _
  have hiff : Function.Bijective (fun x : A => x + x) ↔ Odd (Fintype.card A) := by
    constructor
    · intro hb
      by_contra hn
      have h2 : 2 ∣ Fintype.card A := by
        rw [Nat.not_odd_iff_even] at hn
        exact even_iff_two_dvd.mp hn
      haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card 2 h2
      have hx0 : x ≠ 0 := by
        intro h
        rw [h, addOrderOf_zero] at hx
        omega
      have h3 : x + x = 0 + 0 := by
        have : (2 : ℕ) • x = 0 := by rw [← hx]; exact addOrderOf_nsmul_eq_zero x
        rw [two_nsmul] at this
        simpa using this
      exact hx0 (hb.1 h3)
    · exact odd_bij A
  refine ⟨hiff, fun hodd => ?_⟩
  have hb := odd_bij A hodd
  refine ⟨Measurable.of_discrete, ?_⟩
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, Measure.count_apply (MeasurableSet.of_discrete),
    Measure.count_apply hs]
  rw [← hb.1.encard_image, Set.image_preimage_eq s hb.2]
