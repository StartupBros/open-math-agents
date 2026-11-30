import OMAStatements.S_oeis_a121255

open OMA.S_oeis_a121255

open PowerSeries

private abbrev V := ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ

private def tbl : List (ℕ × ℕ × ℕ × V) :=
  [(0, 0, 0, (0, 5, 0, 0, 0, 0, 0, 0)),
    (0, 0, 6, ((-2 : ℤ), 0, (-4 : ℤ), 8, 0, 0, 0, 0)),
    (0, 0, 10, ((-4 : ℤ), 0, 12, (-4 : ℤ), 0, 0, 0, 0)),
    (0, 3, 5, (5, 0, 0, 0, 0, 0, 0, 0)),
    (0, 3, 9, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (0, 12, 5, (5, 0, 0, 0, 0, 0, 0, 0)),
    (0, 12, 9, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (0, 15, 0, (5, 0, 0, 0, 0, 0, 0, 0)),
    (0, 15, 6, ((-4 : ℤ), 0, 12, (-4 : ℤ), 0, 0, 0, 0)),
    (0, 15, 10, (12, (-10 : ℤ), (-16 : ℤ), 12, 0, 10, 0, 0)),
    (1, 1, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (1, 1, 4, (0, 0, 0, 0, 0, 0, 5, 0)),
    (1, 1, 8, (0, 0, 0, 0, 0, 0, 5, 5)),
    (1, 13, 5, (0, 0, 0, 0, 0, 0, 5, 0)),
    (1, 13, 9, (0, 0, 0, 0, 0, 0, 0, 10)),
    (2, 2, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (2, 2, 4, (0, 0, 0, 0, 0, 0, 10, 0)),
    (2, 2, 8, (0, 0, 0, 0, 0, 0, 0, 25)),
    (2, 14, 5, (0, 0, 0, 0, 0, 0, 5, 0)),
    (2, 14, 9, (0, 0, 0, 0, 0, 0, 0, 15)),
    (3, 0, 1, (5, 0, 0, 0, 0, 0, 0, 0)),
    (3, 0, 5, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (3, 0, 7, ((-4 : ℤ), 0, 12, (-4 : ℤ), 0, 0, 0, 0)),
    (3, 0, 9, (10, (-5 : ℤ), 0, 0, 0, 5, 0, 0)),
    (3, 3, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (3, 3, 6, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (3, 3, 8, (0, 0, 0, 0, 0, 0, 5, 0)),
    (3, 3, 10, (20, (-10 : ℤ), 0, 0, 0, 10, 0, 0)),
    (3, 12, 6, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (3, 12, 10, (20, (-10 : ℤ), 0, 0, 0, 10, 0, 0)),
    (3, 15, 1, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (3, 15, 5, (10, (-5 : ℤ), 0, 0, 0, 5, 0, 0)),
    (3, 15, 7, (12, (-10 : ℤ), (-16 : ℤ), 12, 0, 10, 0, 0)),
    (3, 15, 9, ((-15 : ℤ), 10, 0, 0, 0, (-10 : ℤ), (-5 : ℤ), 0)),
    (4, 4, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (4, 4, 4, (0, 0, 0, 0, 0, 0, 5, 0)),
    (4, 4, 8, (0, 0, 0, 0, 0, 0, 5, 5)),
    (4, 7, 5, (0, 0, 0, 0, 0, 0, 5, 0)),
    (4, 7, 9, (0, 0, 0, 0, 0, 0, 0, 10)),
    (5, 5, 0, (0, 0, 0, 0, 5, 0, 0, 0)),
    (6, 6, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (6, 6, 8, (0, 0, 0, 0, 0, 0, 5, 0)),
    (7, 4, 7, (0, 0, 0, 0, 0, 0, 5, 0)),
    (7, 7, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (7, 7, 4, (0, 0, 0, 0, 0, 0, 5, 0)),
    (7, 7, 8, (0, 0, 0, 0, 0, 0, 0, 5)),
    (8, 8, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (8, 8, 4, (0, 0, 0, 0, 0, 0, 10, 0)),
    (8, 8, 8, (0, 0, 0, 0, 0, 0, 0, 25)),
    (8, 11, 5, (0, 0, 0, 0, 0, 0, 5, 0)),
    (8, 11, 9, (0, 0, 0, 0, 0, 0, 0, 15)),
    (9, 9, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (9, 9, 8, (0, 0, 0, 0, 0, 0, 5, 0)),
    (10, 10, 0, (0, 0, 0, 0, 5, 0, 0, 0)),
    (11, 8, 3, (0, 0, 0, 0, 0, 0, 5, 0)),
    (11, 8, 7, (0, 0, 0, 0, 0, 0, 0, 15)),
    (11, 11, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (11, 11, 4, (0, 0, 0, 0, 0, 0, 5, 0)),
    (11, 11, 8, (0, 0, 0, 0, 0, 0, 0, 10)),
    (12, 0, 1, (5, 0, 0, 0, 0, 0, 0, 0)),
    (12, 0, 5, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (12, 0, 7, ((-4 : ℤ), 0, 12, (-4 : ℤ), 0, 0, 0, 0)),
    (12, 0, 9, (10, (-5 : ℤ), 0, 0, 0, 5, 0, 0)),
    (12, 3, 6, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (12, 3, 10, (20, (-10 : ℤ), 0, 0, 0, 10, 0, 0)),
    (12, 12, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (12, 12, 6, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (12, 12, 8, (0, 0, 0, 0, 0, 0, 5, 0)),
    (12, 12, 10, (20, (-10 : ℤ), 0, 0, 0, 10, 0, 0)),
    (12, 15, 1, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (12, 15, 5, (10, (-5 : ℤ), 0, 0, 0, 5, 0, 0)),
    (12, 15, 7, (12, (-10 : ℤ), (-16 : ℤ), 12, 0, 10, 0, 0)),
    (12, 15, 9, ((-15 : ℤ), 10, 0, 0, 0, (-10 : ℤ), (-5 : ℤ), 0)),
    (13, 1, 7, (0, 0, 0, 0, 0, 0, 5, 0)),
    (13, 13, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (13, 13, 4, (0, 0, 0, 0, 0, 0, 5, 0)),
    (13, 13, 8, (0, 0, 0, 0, 0, 0, 0, 5)),
    (14, 2, 3, (0, 0, 0, 0, 0, 0, 5, 0)),
    (14, 2, 7, (0, 0, 0, 0, 0, 0, 0, 15)),
    (14, 14, 0, (0, 0, 0, 0, 0, 5, 0, 0)),
    (14, 14, 4, (0, 0, 0, 0, 0, 0, 5, 0)),
    (14, 14, 8, (0, 0, 0, 0, 0, 0, 0, 10)),
    (15, 0, 0, (5, 0, 0, 0, 0, 0, 0, 0)),
    (15, 0, 6, ((-4 : ℤ), 0, 12, (-4 : ℤ), 0, 0, 0, 0)),
    (15, 0, 10, (12, (-10 : ℤ), (-16 : ℤ), 12, 0, 10, 0, 0)),
    (15, 3, 5, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (15, 3, 9, (10, (-5 : ℤ), 0, 0, 0, 5, 0, 0)),
    (15, 12, 5, ((-5 : ℤ), 5, 0, 0, 0, (-5 : ℤ), 0, 0)),
    (15, 12, 9, (10, (-5 : ℤ), 0, 0, 0, 5, 0, 0)),
    (15, 15, 0, ((-5 : ℤ), 5, 0, 0, 0, 0, 0, 0)),
    (15, 15, 6, (12, (-10 : ℤ), (-16 : ℤ), 12, 0, 10, 0, 0)),
    (15, 15, 10, ((-36 : ℤ), 20, 28, (-16 : ℤ), 0, (-20 : ℤ), 0, 0))]

set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 400000 in
private instance instDecEqV : DecidableEq V :=
  inferInstanceAs (DecidableEq (ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ × ℤ))

private def al (s t c : ℕ) : V :=
  match tbl.find? (fun e => e.1 == s && e.2.1 == t && e.2.2.1 == c) with
  | some e => e.2.2.2
  | none => 0

private def Mt : V → V
  | (a0, a1, a2, a3, a4, _, d1, d2) => (a0 + a1 + a2 + a3, a0 + 2 * a1 + a2 + 2 * a3, a2 + a3,
      a2 + 2 * a3, a4, d1, d2, 0)

private lemma table_step : ∀ s : Pair, ∀ t : Pair, ∀ c : ℕ, c < 11 →
    Mt (al s.val t.val c) = ((unitSteps s).map (fun u =>
      if u.2 ≤ c then al u.1.val t.val (c - u.2) else 0)).sum := by
  decide +kernel

private def dot (a b : V) : ℤ :=
  a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2.1 * b.2.2.2.1 +
    a.2.2.2.2.1 * b.2.2.2.2.1 + a.2.2.2.2.2.1 * b.2.2.2.2.2.1 +
    a.2.2.2.2.2.2.1 * b.2.2.2.2.2.2.1 + a.2.2.2.2.2.2.2 * b.2.2.2.2.2.2.2

private def dotHom (b : V) : V →+ ℤ where
  toFun a := dot a b
  map_zero' := by simp [dot]
  map_add' x y := by
    simp only [dot, Prod.fst_add, Prod.snd_add]
    ring

private def Bv (n : ℕ) : V :=
  ((Nat.fib (2 * n) : ℤ), (Nat.fib (2 * n + 1) : ℤ), (n : ℤ) * Nat.fib (2 * n),
    (n : ℤ) * Nat.fib (2 * n + 1), 1, if n = 0 then 1 else 0, if n = 1 then 1 else 0,
    if n = 2 then 1 else 0)

private lemma table_base : ∀ s : Pair, ∀ t : Pair, ∀ c : ℕ, c < 11 →
    dot (al s.val t.val c) (0, 1, 0, 0, 1, 1, 0, 0) = if s = t ∧ c = 0 then 5 else 0 := by
  decide +kernel

private lemma Bv_zero : Bv 0 = (0, 1, 0, 0, 1, 1, 0, 0) := by
  simp [Bv]

private lemma fib_two_succ (n : ℕ) :
    (Nat.fib (2 * (n + 1)) : ℤ) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) ∧
    (Nat.fib (2 * (n + 1) + 1) : ℤ) = Nat.fib (2 * n) + 2 * Nat.fib (2 * n + 1) := by
  have h1 : Nat.fib (2 * (n + 1)) = Nat.fib (2 * n) + Nat.fib (2 * n + 1) := by
    rw [show 2 * (n + 1) = 2 * n + 2 by ring, Nat.fib_add_two]
  have h2 : Nat.fib (2 * (n + 1) + 1) = Nat.fib (2 * n + 1) + Nat.fib (2 * (n + 1)) := by
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.fib_add_two,
      show 2 * n + 1 + 1 = 2 * (n + 1) by ring]
  constructor
  · exact_mod_cast h1
  · rw [h2, h1]
    push_cast
    ring

private lemma dot_Mt (a : V) (n : ℕ) : dot a (Bv (n + 1)) = dot (Mt a) (Bv n) := by
  obtain ⟨a0, a1, a2, a3, a4, d0, d1, d2⟩ := a
  obtain ⟨h1, h2⟩ := fib_two_succ n
  simp only [dot, Bv, Mt, h1, h2]
  split_ifs <;> first | contradiction | omega | (push_cast; ring)

private def cnt (n : ℕ) (s t : Pair) (c : ℕ) : ℤ := ((walks n s).count (t, c) : ℤ)

private lemma count_map_shift (L : List (Pair × ℕ)) (k : ℕ) (t : Pair) (c : ℕ) :
    (L.map (fun v => (v.1, k + v.2))).count (t, c) =
      if k ≤ c then L.count (t, c - k) else 0 := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [List.map_cons, List.count_cons, ih, List.count_cons]
    obtain ⟨v1, v2⟩ := v
    by_cases hk : k ≤ c
    · simp only [hk, if_true]
      congr 1
      have hiff : (k + v2 = c) ↔ (v2 = c - k) := by omega
      simp [hiff]
    · simp only [hk, if_false, zero_add]
      have hne : ¬ (k + v2 = c) := by omega
      simp [hne]

private lemma cnt_succ (n : ℕ) (s t : Pair) (c : ℕ) :
    cnt (n + 1) s t c = ((unitSteps s).map (fun u =>
      if u.2 ≤ c then cnt n u.1 t (c - u.2) else 0)).sum := by
  unfold cnt
  rw [show walks (n + 1) s = (unitSteps s).flatMap
      (fun u => (walks n u.1).map fun v => (v.1, u.2 + v.2)) from rfl]
  rw [List.count_flatMap, Nat.cast_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro u _
  simp only [Function.comp, count_map_shift]
  split_ifs <;> simp

private lemma main_form : ∀ n : ℕ, ∀ s t : Pair, ∀ c : ℕ, c ≤ 10 →
    5 * cnt n s t c = dot (al s.val t.val c) (Bv n) := by
  intro n
  induction n with
  | zero =>
    intro s t c hc
    rw [Bv_zero, table_base s t c (by omega)]
    rcases eq_or_ne s t with hs | hs <;> rcases eq_or_ne c 0 with hc0 | hc0
    · subst hs
      subst hc0
      simp [cnt, walks]
    · subst hs
      simp [cnt, walks, List.count_cons, hc0, Ne.symm hc0]
    · simp [cnt, walks, List.count_cons, hs, Ne.symm hs]
    · simp [cnt, walks, List.count_cons, hs, Ne.symm hs]
  | succ n ih =>
    intro s t c hc
    rw [cnt_succ, ← List.sum_map_mul_left, dot_Mt, table_step s t c (by omega)]
    rw [show dot (List.sum ((unitSteps s).map (fun u =>
        if u.2 ≤ c then al u.1.val t.val (c - u.2) else 0))) (Bv n) =
        dotHom (Bv n) (List.sum ((unitSteps s).map (fun u =>
        if u.2 ≤ c then al u.1.val t.val (c - u.2) else 0))) from rfl, map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro u _
    simp only [Function.comp]
    split_ifs with h
    · rw [ih u.1 t (c - u.2) (by omega)]
      rfl
    · simp [dotHom, dot]

private lemma diag_sum : (∑ s : Pair, al s.val s.val 10) =
    ((0 : ℤ), (0 : ℤ), (40 : ℤ), (-20 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ), (0 : ℤ)) := by
  decide +kernel

private def G (n : ℕ) : ℤ := 8 * (n : ℤ) * Nat.fib (2 * n) - 4 * (n : ℤ) * Nat.fib (2 * n + 1)

private lemma circ_eq (n : ℕ) : circuits n 10 = G n := by
  have h5 : 5 * circuits n 10 = 5 * G n := by
    calc 5 * circuits n 10 = ∑ s : Pair, 5 * cnt n s s 10 := by
          unfold circuits
          rw [Finset.mul_sum]
          rfl
      _ = ∑ s : Pair, dotHom (Bv n) (al s.val s.val 10) :=
          Finset.sum_congr rfl (fun s _ => main_form n s s 10 (le_refl _))
      _ = dotHom (Bv n) (∑ s : Pair, al s.val s.val 10) := (map_sum _ _ _).symm
      _ = 5 * G n := by
          rw [diag_sum]
          show dot _ (Bv n) = 5 * G n
          simp only [dot, Bv, G]
          ring
  linarith

private lemma diffG (k : ℕ) :
    G (k + 4) - 6 * G (k + 3) + 11 * G (k + 2) - 6 * G (k + 1) + G k = 0 := by
  show G (k + 1 + 1 + 1 + 1) - 6 * G (k + 1 + 1 + 1) + 11 * G (k + 1 + 1) - 6 * G (k + 1) +
    G k = 0
  unfold G
  rw [(fib_two_succ (k + 1 + 1 + 1)).1, (fib_two_succ (k + 1 + 1 + 1)).2,
    (fib_two_succ (k + 1 + 1)).1, (fib_two_succ (k + 1 + 1)).2,
    (fib_two_succ (k + 1)).1, (fib_two_succ (k + 1)).2,
    (fib_two_succ k).1, (fib_two_succ k).2]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a121255.main := by
  have hfun : (fun n => circuits n 10) = G := funext circ_eq
  refine ⟨?_, ?_, ?_⟩
  · intro n
    simp only [difference, circ_eq]
    linarith [diffG n]
  · have hser : series 10 = PowerSeries.mk G := by
      unfold series
      rw [← hfun]
    have e : series 10 * (1 - 3 * X + X ^ 2) ^ 2 = series 10 - (6 : ℤ) • (series 10 * X ^ 1) +
        (11 : ℤ) • (series 10 * X ^ 2) - (6 : ℤ) • (series 10 * X ^ 3) + series 10 * X ^ 4 := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    have e2 : (4 * X ^ 2 * (2 - 3 * X) : S) = (8 : ℤ) • X ^ 2 - (12 : ℤ) • X ^ 3 := by
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e, e2]
    ext m
    simp only [map_add, map_sub, map_zsmul, coeff_mul_X_pow', coeff_X_pow, smul_eq_mul, hser,
      coeff_mk]
    rcases Nat.lt_or_ge m 4 with hm | hm
    · interval_cases m <;> norm_num [G]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      have a1 : 1 ≤ k + 4 := by omega
      have a2 : 2 ≤ k + 4 := by omega
      have a3 : 3 ≤ k + 4 := by omega
      have a4 : 4 ≤ k + 4 := by omega
      have b2 : k + 4 ≠ 2 := by omega
      have b3 : k + 4 ≠ 3 := by omega
      simp only [a1, a2, a3, a4, b2, b3, if_true, if_false,
        show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
        show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega]
      linarith [diffG k]
  · funext n
    rw [circ_eq]
    cases n with
    | zero => simp [G, formula]
    | succ n =>
      unfold G
      simp only [formula, stride, add_zero]
      rw [(fib_two_succ n).1, (fib_two_succ n).2]
      push_cast
      ring
