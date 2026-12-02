import OMAStatements.S_mo_336535

open OMA.S_mo_336535

open Finset

private lemma matching_exists {E α β : Type} [DecidableEq E] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (D : ℕ) (hD : 0 < D) (S : Finset E) (a : E → α) (b : E → β)
    (ha : ∀ i, (S.filter (fun e => a e = i)).card ≤ D)
    (hb : ∀ j, (S.filter (fun e => b e = j)).card ≤ D) :
    ∃ M ⊆ S, (∀ e ∈ M, ∀ e' ∈ M, a e = a e' → e = e') ∧
      (∀ e ∈ M, ∀ e' ∈ M, b e = b e' → e = e') ∧
      (∀ i, (S.filter (fun e => a e = i)).card = D → ∃ e ∈ M, a e = i) ∧
      (∀ j, (S.filter (fun e => b e = j)).card = D → ∃ e ∈ M, b e = j) := by
  classical
  set degA : α → ℕ := fun i => (S.filter (fun e => a e = i)).card with hdegA
  set degB : β → ℕ := fun j => (S.filter (fun e => b e = j)).card with hdegB
  set cnt : α → β → ℕ := fun i j => (S.filter (fun e => a e = i ∧ b e = j)).card with hcnt
  have rowA : ∀ i, ∑ j, cnt i j = degA i := by
    intro i
    simp only [hdegA, hcnt]
    rw [card_eq_sum_card_fiberwise (f := b) (t := univ) (fun e _ => mem_univ _)]
    refine sum_congr rfl (fun j _ => ?_)
    rw [filter_filter]
  have colB : ∀ j, ∑ i, cnt i j = degB j := by
    intro j
    simp only [hdegB, hcnt]
    rw [card_eq_sum_card_fiberwise (f := a) (t := univ) (fun e _ => mem_univ _)]
    refine sum_congr rfl (fun i _ => ?_)
    rw [filter_filter]
    congr 1
    ext e
    simp only [mem_filter]
    tauto
  let w : α ⊕ β → β ⊕ α → ℕ :=
    Sum.elim (fun i => Sum.elim (fun j => cnt i j) (fun i' => if i = i' then D - degA i else 0))
      (fun j => Sum.elim (fun j' => if j = j' then D - degB j else 0) (fun i => cnt i j))
  have hrow : ∀ x, ∑ y, w x y = D := by
    intro x
    rcases x with i | j
    · rw [Fintype.sum_sum_type]
      simp only [w, Sum.elim_inl, Sum.elim_inr]
      rw [rowA, Finset.sum_ite_eq, if_pos (mem_univ _)]
      have : degA i ≤ D := ha i
      omega
    · rw [Fintype.sum_sum_type]
      simp only [w, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_ite_eq, if_pos (mem_univ _), colB]
      have : degB j ≤ D := hb j
      omega
  have hcol : ∀ y, ∑ x, w x y = D := by
    intro y
    rcases y with j | i
    · rw [Fintype.sum_sum_type]
      simp only [w, Sum.elim_inl, Sum.elim_inr]
      rw [colB, Finset.sum_ite_eq', if_pos (mem_univ _)]
      have : degB j ≤ D := hb j
      omega
    · rw [Fintype.sum_sum_type]
      simp only [w, Sum.elim_inl, Sum.elim_inr]
      rw [Finset.sum_ite_eq', if_pos (mem_univ _), rowA]
      have : degA i ≤ D := ha i
      omega
  let t : α ⊕ β → Finset (β ⊕ α) := fun x => univ.filter (fun y => 0 < w x y)
  have hall : ∀ s : Finset (α ⊕ β), s.card ≤ (s.biUnion t).card := by
    intro s
    set N := s.biUnion t
    have h1 : ∑ x ∈ s, ∑ y ∈ N, w x y = D * s.card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl (fun x hx => ?_)
      rw [← hrow x]
      apply sum_subset (subset_univ _)
      intro y _ hy
      by_contra hne
      apply hy
      exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, Nat.pos_of_ne_zero hne⟩⟩
    have h2 : ∑ x ∈ s, ∑ y ∈ N, w x y ≤ D * N.card := by
      rw [sum_comm]
      calc ∑ y ∈ N, ∑ x ∈ s, w x y ≤ ∑ y ∈ N, ∑ x, w x y :=
            sum_le_sum (fun y _ => sum_le_sum_of_subset (subset_univ _))
        _ = ∑ _y ∈ N, D := sum_congr rfl (fun y _ => hcol y)
        _ = D * N.card := by rw [sum_const, smul_eq_mul, mul_comm]
    rw [h1] at h2
    exact Nat.le_of_mul_le_mul_left h2 hD
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have hfpos : ∀ x, 0 < w x (f x) := fun x => (mem_filter.mp (hft x)).2
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [add_comm]⟩
  have hex : ∀ p : {i : α // ∃ j, f (Sum.inl i) = Sum.inl j},
      ∃ e, e ∈ S ∧ a e = p.1 ∧ f (Sum.inl p.1) = Sum.inl (b e) := by
    rintro ⟨i, j, hj⟩
    have hpos := hfpos (Sum.inl i)
    rw [hj] at hpos
    simp only [w, Sum.elim_inl, hcnt] at hpos
    obtain ⟨e, he⟩ := card_pos.mp hpos
    rw [mem_filter] at he
    exact ⟨e, he.1, he.2.1, by rw [hj, he.2.2]⟩
  choose g hgS hga hgb using hex
  refine ⟨univ.image g, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨p, -, rfl⟩ := mem_image.mp he
    exact hgS p
  · intro e he e' he' h
    obtain ⟨p, -, rfl⟩ := mem_image.mp he
    obtain ⟨p', -, rfl⟩ := mem_image.mp he'
    rw [hga, hga] at h
    rw [Subtype.ext h]
  · intro e he e' he' h
    obtain ⟨p, -, rfl⟩ := mem_image.mp he
    obtain ⟨p', -, rfl⟩ := mem_image.mp he'
    have h1 := hgb p
    have h2 := hgb p'
    rw [h, ← h2] at h1
    rw [Subtype.ext (Sum.inl_injective (hfinj h1))]
  · intro i hi
    have hpos := hfpos (Sum.inl i)
    rcases hfi : f (Sum.inl i) with j | i'
    · exact ⟨g ⟨i, j, hfi⟩, mem_image_of_mem _ (mem_univ _), hga _⟩
    · exfalso
      rw [hfi] at hpos
      simp only [w, Sum.elim_inl, Sum.elim_inr] at hpos
      split_ifs at hpos
      · simp only [hdegA] at hpos
        omega
      · omega
  · intro j hj
    obtain ⟨x, hx⟩ := hfbij.2 (Sum.inl j)
    have hpos := hfpos x
    rw [hx] at hpos
    rcases x with i | j'
    · refine ⟨g ⟨i, j, hx⟩, mem_image_of_mem _ (mem_univ _), ?_⟩
      have h2 := hgb ⟨i, j, hx⟩
      exact Sum.inl_injective (h2.symm.trans hx)
    · exfalso
      simp only [w, Sum.elim_inl, Sum.elim_inr] at hpos
      split_ifs at hpos with hjj
      · subst hjj
        simp only [hdegB] at hpos
        omega
      · omega

private lemma konig {E α β : Type} [DecidableEq E] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a : E → α) (b : E → β) :
    ∀ (d : ℕ) (S : Finset E), (∀ i, (S.filter (fun e => a e = i)).card ≤ d) →
      (∀ j, (S.filter (fun e => b e = j)).card ≤ d) →
      ∃ c : E → ℕ, (∀ e ∈ S, c e < d) ∧
        (∀ e ∈ S, ∀ e' ∈ S, a e = a e' → c e = c e' → e = e') ∧
        (∀ e ∈ S, ∀ e' ∈ S, b e = b e' → c e = c e' → e = e') := by
  intro d
  induction d with
  | zero =>
    intro S ha _
    have hS : S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      have := ha (a e)
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
      exact this he rfl
    subst hS
    exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ d ih =>
    intro S ha hb
    obtain ⟨M, hMS, hMa, hMb, hcova, hcovb⟩ := matching_exists (d + 1) d.succ_pos S a b ha hb
    have ha' : ∀ i, ((S \ M).filter (fun e => a e = i)).card ≤ d := by
      intro i
      rcases Nat.lt_or_ge ((S.filter (fun e => a e = i)).card) (d + 1) with h | h
      · exact le_trans (card_le_card (filter_subset_filter _ sdiff_subset)) (by omega)
      · obtain ⟨e, heM, hea⟩ := hcova i (le_antisymm (ha i) h)
        have hsub : (S \ M).filter (fun e => a e = i) ⊆ (S.filter (fun e => a e = i)).erase e := by
          intro x hx
          simp only [mem_filter, mem_sdiff] at hx
          simp only [mem_erase, mem_filter]
          exact ⟨fun h' => hx.1.2 (h' ▸ heM), hx.1.1, hx.2⟩
        have hemem : e ∈ S.filter (fun e => a e = i) := mem_filter.mpr ⟨hMS heM, hea⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem hemem] at h1
        have := ha i
        omega
    have hb' : ∀ j, ((S \ M).filter (fun e => b e = j)).card ≤ d := by
      intro j
      rcases Nat.lt_or_ge ((S.filter (fun e => b e = j)).card) (d + 1) with h | h
      · exact le_trans (card_le_card (filter_subset_filter _ sdiff_subset)) (by omega)
      · obtain ⟨e, heM, heb⟩ := hcovb j (le_antisymm (hb j) h)
        have hsub : (S \ M).filter (fun e => b e = j) ⊆ (S.filter (fun e => b e = j)).erase e := by
          intro x hx
          simp only [mem_filter, mem_sdiff] at hx
          simp only [mem_erase, mem_filter]
          exact ⟨fun h' => hx.1.2 (h' ▸ heM), hx.1.1, hx.2⟩
        have hemem : e ∈ S.filter (fun e => b e = j) := mem_filter.mpr ⟨hMS heM, heb⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem hemem] at h1
        have := hb j
        omega
    obtain ⟨c', hc'lt, hc'a, hc'b⟩ := ih (S \ M) ha' hb'
    have hsd : ∀ e ∈ S, e ∉ M → e ∈ S \ M := fun e he hm => mem_sdiff.mpr ⟨he, hm⟩
    refine ⟨fun e => if e ∈ M then d else c' e, ?_, ?_, ?_⟩
    · intro e he
      by_cases hm : e ∈ M
      · simp [hm]
      · simp only [hm, if_false]
        have := hc'lt e (hsd e he hm)
        omega
    · intro e he e' he' hae hce
      by_cases hm : e ∈ M <;> by_cases hm' : e' ∈ M
      · exact hMa e hm e' hm' hae
      · simp only [hm, hm', if_true, if_false] at hce
        have := hc'lt e' (hsd e' he' hm')
        omega
      · simp only [hm, hm', if_true, if_false] at hce
        have := hc'lt e (hsd e he hm)
        omega
      · simp only [hm, hm', if_false] at hce
        exact hc'a e (hsd e he hm) e' (hsd e' he' hm') hae hce
    · intro e he e' he' hbe hce
      by_cases hm : e ∈ M <;> by_cases hm' : e' ∈ M
      · exact hMb e hm e' hm' hbe
      · simp only [hm, hm', if_true, if_false] at hce
        have := hc'lt e' (hsd e' he' hm')
        omega
      · simp only [hm, hm', if_true, if_false] at hce
        have := hc'lt e (hsd e he hm)
        omega
      · simp only [hm, hm', if_false] at hce
        exact hc'b e (hsd e he hm) e' (hsd e' he' hm') hbe hce

private lemma extract {E ι : Type} [DecidableEq E] [DecidableEq ι] {d : ℕ}
    {F : ι → Finset E} {S : Finset E} (h : IsPartialTransversal (repeatFamily d F) S) :
    ∃ a : E → Option ι, (∀ e ∈ S, ∃ i, a e = some i ∧ e ∈ F i) ∧
      ∀ x, (S.filter (fun e => a e = x)).card ≤ d := by
  classical
  obtain ⟨I, f, hinj, hmem, himg⟩ := h
  have hS : ∀ e ∈ S, ∃ p : I, f p = e := by
    intro e he
    rw [← himg] at he
    obtain ⟨p, -, hp⟩ := mem_image.mp he
    exact ⟨p, hp⟩
  let a : E → Option ι := fun e =>
    if h : ∃ p : I, f p = e then some (Classical.choose h).1.1 else none
  let kk : E → ℕ := fun e =>
    if h : ∃ p : I, f p = e then (Classical.choose h).1.2.val else d
  refine ⟨a, ?_, ?_⟩
  · intro e he
    have h := hS e he
    refine ⟨(Classical.choose h).1.1, by simp only [a, dif_pos h], ?_⟩
    have hspec := Classical.choose_spec h
    have := hmem (Classical.choose h)
    rw [hspec] at this
    exact this
  · intro x
    calc (S.filter (fun e => a e = x)).card ≤ (range d).card := by
          apply card_le_card_of_injOn kk
          · intro e he
            have he' := (mem_filter.mp he).1
            have h := hS e he'
            simp only [coe_range, Set.mem_Iio, kk, dif_pos h]
            exact (Classical.choose h).1.2.isLt
          · intro e he e' he' hk
            have he1 := mem_filter.mp he
            have he1' := mem_filter.mp he'
            have h := hS e he1.1
            have h' := hS e' he1'.1
            simp only [kk, dif_pos h, dif_pos h'] at hk
            have ha := he1.2.trans he1'.2.symm
            simp only [a, dif_pos h, dif_pos h', Option.some.injEq] at ha
            have hp : Classical.choose h = Classical.choose h' :=
              Subtype.ext (Prod.ext ha (Fin.ext hk))
            rw [← Classical.choose_spec h, ← Classical.choose_spec h', hp]
      _ = d := card_range d

private lemma build {E ι : Type} [DecidableEq E] [DecidableEq ι]
    {F : ι → Finset E} {T : Finset E} (a : E → Option ι)
    (h1 : ∀ e ∈ T, ∃ i, a e = some i ∧ e ∈ F i) (h2 : ∀ e ∈ T, ∀ e' ∈ T, a e = a e' → e = e') :
    IsPartialTransversal F T := by
  classical
  let I : Finset ι := T.biUnion (fun e => (a e).toFinset)
  have hI : ∀ i : I, ∃ e, e ∈ T ∧ a e = some i.1 := by
    intro i
    obtain ⟨e, he, hi⟩ := mem_biUnion.mp i.2
    exact ⟨e, he, Option.mem_toFinset.mp hi⟩
  choose g hgT hga using hI
  refine ⟨I, g, ?_, ?_, ?_⟩
  · intro i i' h
    apply Subtype.ext
    have h3 := hga i
    rw [h, hga i'] at h3
    exact (Option.some_injective _ h3).symm
  · intro i
    obtain ⟨j, hj, hmem⟩ := h1 (g i) (hgT i)
    rw [hga i] at hj
    rw [Option.some_injective _ hj]
    exact hmem
  · ext e
    constructor
    · intro he
      obtain ⟨i, -, rfl⟩ := mem_image.mp he
      exact hgT i
    · intro he
      obtain ⟨j, hj, -⟩ := h1 e he
      have hjI : j ∈ I := mem_biUnion.mpr ⟨e, he, Option.mem_toFinset.mpr hj⟩
      refine mem_image.mpr ⟨⟨j, hjI⟩, mem_attach _ _, ?_⟩
      apply h2 _ (hgT _) _ he
      rw [hga, hj]

private lemma forward {E ι : Type} [DecidableEq E] [DecidableEq ι] (d : ℕ) (F : ι → Finset E)
    (X : Fin d → Finset E) (hX : ∀ k, IsPartialTransversal F (X k)) :
    IsPartialTransversal (repeatFamily d F) (univ.biUnion X) := by
  classical
  choose I f hinj hmem himg using hX
  have hq : ∀ e : {e // e ∈ univ.biUnion X}, ∃ q : ι × Fin d, ∃ h : q.1 ∈ I q.2,
      f q.2 ⟨q.1, h⟩ = e.1 := by
    rintro ⟨e, he⟩
    obtain ⟨k, -, hk⟩ := mem_biUnion.mp he
    rw [← himg k] at hk
    obtain ⟨p, -, hp⟩ := mem_image.mp hk
    exact ⟨(p.1, k), p.2, hp⟩
  choose q hqI hqf using hq
  let J : Finset (ι × Fin d) := (univ.biUnion X).attach.image q
  have hJ : ∀ p : J, ∃ e : {e // e ∈ univ.biUnion X}, q e = p.1 := by
    intro p
    obtain ⟨e, -, he⟩ := mem_image.mp p.2
    exact ⟨e, he⟩
  choose r hr using hJ
  have fcongr : ∀ q1 q2 : ι × Fin d, q1 = q2 → ∀ (h1 : q1.1 ∈ I q1.2) (h2 : q2.1 ∈ I q2.2),
      f q1.2 ⟨q1.1, h1⟩ = f q2.2 ⟨q2.1, h2⟩ := by
    rintro q1 q2 rfl h1 h2
    rfl
  have key : ∀ e e' : {e // e ∈ univ.biUnion X}, q e = q e' → e = e' := by
    intro e e' h
    apply Subtype.ext
    rw [← hqf e, ← hqf e']
    exact fcongr _ _ h _ _
  refine ⟨J, fun p => (r p).1, ?_, ?_, ?_⟩
  · intro p p' h
    apply Subtype.ext
    rw [← hr p, ← hr p', Subtype.ext h]
  · intro p
    show (r p).1 ∈ F p.1.1
    have h1 : (r p).1 ∈ F (q (r p)).1 := by
      rw [← hqf (r p)]
      exact hmem _ _
    rw [hr p] at h1
    exact h1
  · ext e
    constructor
    · intro he
      obtain ⟨p, -, rfl⟩ := mem_image.mp he
      exact (r p).2
    · intro he
      have hp : q ⟨e, he⟩ ∈ J := mem_image_of_mem _ (mem_attach _ _)
      refine mem_image.mpr ⟨⟨q ⟨e, he⟩, hp⟩, mem_attach _ _, ?_⟩
      have := key _ _ (hr ⟨q ⟨e, he⟩, hp⟩)
      rw [this]

theorem OMA.solution : type_of% @OMA.S_mo_336535.main := by
  intro E _ d m n A B S
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨forward d A X (fun k => (hX k).1), forward d B X (fun k => (hX k).2)⟩
  · rintro ⟨hA, hB⟩
    obtain ⟨a, ha1, ha2⟩ := extract hA
    obtain ⟨b, hb1, hb2⟩ := extract hB
    obtain ⟨c, hclt, hca, hcb⟩ := konig a b d S ha2 hb2
    refine ⟨fun k => S.filter (fun e => c e = k.1), fun k => ⟨?_, ?_⟩, ?_⟩
    · apply build a
      · intro e he
        exact ha1 e (mem_filter.mp he).1
      · intro e he e' he' h
        have he1 := mem_filter.mp he
        have he1' := mem_filter.mp he'
        exact hca e he1.1 e' he1'.1 h (he1.2.trans he1'.2.symm)
    · apply build b
      · intro e he
        exact hb1 e (mem_filter.mp he).1
      · intro e he e' he' h
        have he1 := mem_filter.mp he
        have he1' := mem_filter.mp he'
        exact hcb e he1.1 e' he1'.1 h (he1.2.trans he1'.2.symm)
    · ext e
      simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨k, he, -⟩
        exact he
      · intro he
        exact ⟨⟨c e, hclt e he⟩, he, rfl⟩
