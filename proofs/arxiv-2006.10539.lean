import OMAStatements.S_arxiv_2006_10539

open OMA.S_arxiv_2006_10539

private lemma subst_truth {W α κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (σ : α → Formula κ) :
    ∀ (A : Formula α) (w : W),
      (A.subst σ).truth R M w ↔ A.truth R (fun p x => (σ p).truth R M x) w := by
  intro A
  induction A with
  | atom p => intro w; rfl
  | bot => intro w; rfl
  | imp A B ihA ihB =>
    intro w
    simp only [Formula.subst, Formula.truth, ihA, ihB]
  | box A ih =>
    intro w
    simp only [Formula.subst, Formula.truth, ih]

private lemma local_truth {W α : Type*} (R : W → W → Prop)
    (trans : ∀ ⦃x y z⦄, R x y → R y z → R x z) (V V' : α → W → Prop) :
    ∀ (A : Formula α) (w : W), (∀ x, (x = w ∨ R w x) → ∀ p, V p x ↔ V' p x) →
      (A.truth R V w ↔ A.truth R V' w) := by
  intro A
  induction A with
  | atom p => intro w h; exact h w (Or.inl rfl) p
  | bot => intro w h; exact Iff.rfl
  | imp A B ihA ihB =>
    intro w h
    simp only [Formula.truth]
    rw [ihA w h, ihB w h]
  | box A ih =>
    intro w h
    simp only [Formula.truth]
    refine forall₂_congr (fun v hv => ih v (fun x hx p => h x ?_ p))
    rcases hx with rfl | hx
    · exact Or.inr hv
    · exact Or.inr (trans hv hx)

private def disj {κ : Type*} : List (Formula κ) → Formula κ
  | [] => .bot
  | D :: l => .imp (.imp D .bot) (disj l)

private lemma disj_truth {W κ : Type*} (R : W → W → Prop) (M : κ → W → Prop) :
    ∀ (l : List (Formula κ)) (y : W), (disj l).truth R M y ↔ ∃ D ∈ l, D.truth R M y := by
  intro l
  induction l with
  | nil => intro y; simp [disj, Formula.truth]
  | cons D l ih =>
    intro y
    simp only [disj, Formula.truth, ih, List.mem_cons, exists_eq_or_imp]
    by_cases h : D.truth R M y <;> simp [h]

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main := by
  intro W α κ R trans M T agree finiteSuccessors definable
  ext A
  simp only [restrictedLogic, frameLogic, Set.mem_setOf_eq]
  constructor
  · intro hA V w
    classical
    set F : Set W := {x | x = w ∨ R w x} with hFdef
    have hF : F.Finite := by
      have : F = {w} ∪ {v | R w v} := by ext x; simp [hFdef]
      rw [this]; exact (Set.finite_singleton w).union (finiteSuccessors w)
    choose D hD using definable
    let L : α → List (Formula κ) := fun p =>
      (hF.toFinset.toList.filter (fun x => decide (V p x))).map D
    let σ : α → Formula κ := fun p => disj (L p)
    have hσ : ∀ p x, x ∈ F → ((σ p).truth R M x ↔ V p x) := by
      intro p x hx
      simp only [σ, disj_truth, L, List.mem_map, List.mem_filter, Finset.mem_toList,
        Set.Finite.mem_toFinset, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨y, ⟨hyF, hVy⟩, rfl⟩, hDy⟩
        have := (hD y x).mp hDy
        subst this
        exact hVy
      · intro hV
        exact ⟨D x, ⟨x, ⟨hx, hV⟩, rfl⟩, (hD x x).mpr rfl⟩
    have h1 := ((agree _).mp (hA σ)) w
    rw [subst_truth] at h1
    exact (local_truth R trans V _ A w (fun x hx p => (hσ p x hx).symm)).mpr h1
  · intro hA σ
    rw [agree]
    intro w
    rw [subst_truth]
    exact hA _ w
