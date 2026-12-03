import OMAStatements.S_arxiv_2310_20245

open OMA.S_arxiv_2310_20245

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_20245.main := by
  intro V D K E _ _ t b inside residual incident supported bounded
  constructor
  · rintro ⟨d, star, h1, h2⟩
    choose F hF using h2
    refine ⟨d, F, fun k => (hF k).1, fun v => ?_⟩
    rw [← h1 v]
    congr 1
    exact Finset.sum_congr rfl (fun k _ => (hF k).2.2 v)
  · rintro ⟨d, F, hF, hsum⟩
    have hleb : ∀ k v, degree (incident k) (F k) v ≤ b v := by
      intro k v
      calc degree (incident k) (F k) v
          ≤ ∑ k', degree (incident k') (F k') v :=
            Finset.single_le_sum (f := fun k' => degree (incident k') (F k') v)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        _ ≤ degree residual d v + ∑ k', degree (incident k') (F k') v := Nat.le_add_left _ _
        _ = b v := hsum v
    have hdeg0 : ∀ k v, inside k v = false → degree (incident k) (F k) v = 0 := by
      intro k v hv
      unfold degree
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _ he
      have := supported k e v he
      rw [hv] at this
      exact absurd this (by simp)
    have hstar : ∀ k, ∃ star : {v // inside k v = true} → Finset (Fin t),
        ∀ v : {v // inside k v = true}, (star v).card = degree (incident k) (F k) v.1 := by
      intro k
      have : ∀ v : {v // inside k v = true}, ∃ s : Finset (Fin t),
          s.card = degree (incident k) (F k) v.1 := by
        intro v
        have hn : degree (incident k) (F k) v.1 ≤ (Finset.univ : Finset (Fin t)).card := by
          simpa using (hleb k v.1).trans (bounded v.1)
        have hne : (Finset.powersetCard (degree (incident k) (F k) v.1)
            (Finset.univ : Finset (Fin t))).Nonempty := by
          first
            | exact Finset.powersetCard_nonempty.2 hn
            | exact Finset.powersetCard_nonempty hn
        obtain ⟨s, hs⟩ := hne
        exact ⟨s, (Finset.mem_powersetCard.1 hs).2⟩
      choose star hstar using this
      exact ⟨star, hstar⟩
    choose star hstar using hstar
    have hsd : ∀ k v, starDegree (inside k) (star k) v = degree (incident k) (F k) v := by
      intro k v
      unfold starDegree
      split_ifs with h
      · exact hstar k ⟨v, h⟩
      · rw [hdeg0 k v (by simpa using h)]
    refine ⟨d, star, fun v => ?_, fun k => ⟨F k, hF k, fun v => hleb k v, fun v => ?_⟩⟩
    · rw [← hsum v]
      congr 1
      exact Finset.sum_congr rfl (fun k _ => hsd k v)
    · exact (hsd k v).symm
