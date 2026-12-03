import OMAStatements.S_arxiv_2105_04147

open OMA.S_arxiv_2105_04147

private lemma addBit_mono (b : Bool) {s t : Set (List Bool)} (h : s ⊆ t) :
    addBit b s ⊆ addBit b t := Set.image_mono h

private lemma addBit_disj (A B : Set (List Bool)) :
    Disjoint (addBit false A) (addBit true B) := by
  rw [Set.disjoint_left]
  rintro l ⟨a, _, rfl⟩ ⟨b, _, h⟩
  simp at h

open Classical in
private lemma succ_eq (ℓ : ℕ) (F : ℕ → Letter × Letter) (j : ℕ) :
    partialWeights ℓ F (j + 1) =
      (addBit true (if sameClass (F j).1 (F j).2 then
          (partialWeights ℓ F j).2.1 ∪ (partialWeights ℓ F j).2.2
        else (partialWeights ℓ F j).1),
       addBit false (if sameClass (F (j + 1)).1 (F j).1 then (partialWeights ℓ F j).2.1
        else (partialWeights ℓ F j).2.2 ∪ (partialWeights ℓ F j).1),
       addBit false (if sameClass (F (j + 1)).2 (F j).2 then (partialWeights ℓ F j).2.2
        else (partialWeights ℓ F j).2.1 ∪ (partialWeights ℓ F j).1)) := by
  rfl

private lemma inv (ℓ : ℕ) (F : ℕ → Letter × Letter) : ∀ i : ℕ,
    Disjoint (partialWeights ℓ F i).2.1 (partialWeights ℓ F i).1 ∧
    Disjoint (partialWeights ℓ F i).2.2 (partialWeights ℓ F i).1 ∧
    ((partialWeights ℓ F i).2.1 ⊆ (partialWeights ℓ F i).2.2 ∨
      (partialWeights ℓ F i).2.2 ⊆ (partialWeights ℓ F i).2.1) := by
  intro i
  induction i with
  | zero =>
    simp only [partialWeights]
    split_ifs <;> simp
  | succ j ih =>
    rw [succ_eq]
    obtain ⟨_, _, hn⟩ := ih
    refine ⟨addBit_disj _ _, addBit_disj _ _, ?_⟩
    generalize partialWeights ℓ F j = p at hn ⊢
    obtain ⟨bb, ab, ba⟩ := p
    rcases hn with h | h <;> split_ifs <;> first
      | exact Or.inl (addBit_mono _ h)
      | exact Or.inr (addBit_mono _ h)
      | exact Or.inl (addBit_mono _ (Set.union_subset_union_left _ h))
      | exact Or.inr (addBit_mono _ (Set.union_subset_union_left _ h))
      | exact Or.inl (addBit_mono _ Set.subset_union_left)
      | exact Or.inr (addBit_mono _ Set.subset_union_left)

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_04147.main := by
  intro ℓ F _ i _
  have := inv ℓ F i
  generalize partialWeights ℓ F i = p at this ⊢
  obtain ⟨bb, ab, ba⟩ := p
  exact this
