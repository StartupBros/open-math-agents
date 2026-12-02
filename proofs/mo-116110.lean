import OMAStatements.S_mo_116110

open OMA.S_mo_116110

open SimpleGraph

/-!
For every word length the independence numbers of the strong powers agree, so the three
capacities equal that of the five-cycle (its value `√5` is not needed).
* `≥`: the rim is an induced copy of the five-cycle (`some`).
* `≤`: send the hub to rim vertex `3`. Two distinct non-adjacent letters of the wheel go to two
  distinct non-adjacent letters of the cycle, because the hub is non-adjacent only to removed
  spokes `0` or `1`, and `3` is distinct from and non-adjacent to both. So an independent set of
  words maps injectively onto an independent set of words.
-/

private lemma indepNum_le_of {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph V) (G' : SimpleGraph W) (f : V → W)
    (hf : ∀ u v, u ≠ v → ¬ G.Adj u v → f u ≠ f v ∧ ¬ G'.Adj (f u) (f v)) :
    G.indepNum ≤ G'.indepNum := by
  obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
  have hinj : Set.InjOn f (s : Set V) := by
    intro u hu v hv huv
    by_contra h
    exact (hf u v h (hs.1 hu hv h)).1 huv
  have hind : G'.IsIndepSet ((s.image f : Finset W) : Set W) := by
    intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, rfl⟩ := hb
    have huv : u ≠ v := fun h => hab (h ▸ rfl)
    exact (hf u v huv (hs.1 hu hv huv)).2
  calc G.indepNum = s.card := hs.2.symm
    _ = (s.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ G'.indepNum := hind.card_le_indepNum

private lemma strong_lift {V W : Type} (G : SimpleGraph V) (G' : SimpleGraph W) (f : V → W)
    (hf : ∀ u v, u ≠ v → ¬ G.Adj u v → f u ≠ f v ∧ ¬ G'.Adj (f u) (f v)) (k : ℕ) :
    ∀ x y : Fin k → V, x ≠ y → ¬ (strongPower G k).Adj x y →
      (fun i => f (x i)) ≠ (fun i => f (y i)) ∧
        ¬ (strongPower G' k).Adj (fun i => f (x i)) (fun i => f (y i)) := by
  intro x y hxy hn
  have hex : ∃ i, x i ≠ y i ∧ ¬ G.Adj (x i) (y i) := by
    by_contra h
    apply hn
    refine ⟨hxy, fun i => ?_⟩
    by_cases hi : x i = y i
    · exact Or.inl hi
    · right
      by_contra ha
      exact h ⟨i, hi, ha⟩
  obtain ⟨i, hi, ha⟩ := hex
  obtain ⟨h1, h2⟩ := hf (x i) (y i) hi ha
  refine ⟨fun h => h1 (congrFun h i), ?_⟩
  rintro ⟨_, h⟩
  rcases h i with h | h
  · exact h1 h
  · exact h2 h

private lemma indepNum_eq (R : Finset (Fin 5))
    (hR : ∀ i ∈ R, i ≠ 3 ∧ ¬ (cycleGraph 5).Adj 3 i) (k : ℕ) :
    (strongPower (wheel R) k).indepNum = (strongPower (cycleGraph 5) k).indepNum := by
  apply le_antisymm
  · apply indepNum_le_of _ _ (fun x i => (x i).getD 3)
    apply strong_lift (wheel R) (cycleGraph 5) (fun o => o.getD 3)
    intro u v huv hn
    cases u with
    | none =>
      cases v with
      | none => exact absurd rfl huv
      | some j =>
        have hj : j ∈ R := by
          by_contra hj
          exact hn hj
        exact ⟨(hR j hj).1.symm, (hR j hj).2⟩
    | some i =>
      cases v with
      | none =>
        have hi : i ∈ R := by
          by_contra hi
          exact hn hi
        obtain ⟨h1, h2⟩ := hR i hi
        exact ⟨h1, fun h => h2 h.symm⟩
      | some j =>
        have hij : i ≠ j := fun h => huv (h ▸ rfl)
        exact ⟨hij, hn⟩
  · apply indepNum_le_of _ _ (fun x i => some (x i))
    apply strong_lift (cycleGraph 5) (wheel R) some
    intro u v huv hn
    exact ⟨fun h => huv (Option.some_injective _ h), hn⟩

private lemma cap_eq (R : Finset (Fin 5)) (hR : ∀ i ∈ R, i ≠ 3 ∧ ¬ (cycleGraph 5).Adj 3 i) :
    shannonCapacity (wheel R) = shannonCapacity (cycleGraph 5) := by
  unfold shannonCapacity
  congr 1
  funext n
  rw [indepNum_eq R hR]

theorem OMA.solution : type_of% @OMA.S_mo_116110.main := by
  refine ⟨cap_eq ∅ (by simp), cap_eq {0} (by decide), cap_eq {0, 1} (by decide)⟩
