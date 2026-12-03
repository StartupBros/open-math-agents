import OMAStatements.S_arxiv_1807_08610

open OMA.S_arxiv_1807_08610

private lemma walks_neg (S : Steps) (n : ℕ) (x y : ℤ) (hx : x < 0) (hy : y < 0) :
    walks S n x y = 0 := by
  cases n with
  | zero =>
    simp only [walks]
    rw [if_neg (by omega)]
  | succ n =>
    simp only [walks]
    rw [if_pos ⟨hx, hy⟩]

private lemma walks_symm (S : Steps) (n : ℕ) : ∀ x y : ℤ, walks S n x y = walks S n y x := by
  induction n with
  | zero =>
    intro x y
    simp only [walks]
    split_ifs <;> first | rfl | (exfalso; tauto)
  | succ n ih =>
    intro x y
    simp only [walks]
    by_cases h : x < 0 ∧ y < 0
    · rw [if_pos h, if_pos ⟨h.2, h.1⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
      rw [ih (y - 1) (x - 1), ih (y + 1) (x + 1), ih (y - 1) x, ih y (x - 1), ih (y + 1) x,
        ih y (x + 1)]
      ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_08610.main := by
  intro S x y
  refine ⟨?_, ?_⟩
  · simp only [lower, diag, walks]
    split_ifs <;> omega
  · intro n
    dsimp only
    have hZ : ∀ a b : ℤ, a < 0 → b < 0 → walks S n a b = 0 := walks_neg S n
    have hS : ∀ a b : ℤ, a < b → walks S n b a = walks S n a b :=
      fun a b _ => walks_symm S n b a
    have hn1 : walks S n 0 (-1) = walks S n (-1) 0 := hS (-1) 0 (by norm_num)
    have hp1 : walks S n 1 0 = walks S n 0 1 := hS 0 1 (by norm_num)
    have hq1 : ∀ a : ℤ, walks S n a (-1 + a) = walks S n (-1 + a) a :=
      fun a => hS (-1 + a) a (by omega)
    have hq2 : ∀ a : ℤ, walks S n (1 + a) a = walks S n a (1 + a) :=
      fun a => hS a (1 + a) (by omega)
    have hc5 : ∀ a : ℤ, a ≤ -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ 2 ≤ a := by intro a; omega
    have hd5 : ∀ a b : ℤ, a - b ≤ -2 ∨ a = b - 1 ∨ a = b ∨ a = b + 1 ∨ 2 ≤ a - b := by
      intro a b; omega
    rcases hd5 x y with hd | hd | hd | hd | hd <;>
    rcases hc5 x with hx | rfl | rfl | rfl | hx <;>
    rcases hc5 y with hy | rfl | rfl | rfl | hy <;>
    first
      | (exfalso; omega)
      | ((try subst hd)
         simp (disch := omega) only [lower, diag, axis, origin, walks, if_pos, if_neg, hZ, hS,
           and_true, true_and]
         try norm_num
         try simp (disch := omega) only [hS]
         try simp only [hn1, hp1, hq1, hq2]
         first | ring1 | (rw [hq1 x]; ring1) | (rw [hq2 x]; ring1) |
          (rw [hS (x - 1) x (by omega)]; ring1) | skip)
