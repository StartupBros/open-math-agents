import OMAStatements.S_mo_384776

open OMA.S_mo_384776

open scoped TensorProduct

/-! Counterexample over `R = ℤ`: `M = ℚ` and `N = ZMod 2`. The tensor product `ℚ ⊗ ZMod 2` is
zero, so every graded piece of every filtration on it is zero, but the degree-one piece of the
tensor product of the associated graded modules contains the nonzero `Gr_1 ℚ ⊗ Gr_0 (ZMod 2)`. -/

private def FMq : ℕ → Submodule ℤ ℚ
  | 0 => ⊤
  | 1 => Submodule.span ℤ {(1 : ℚ)}
  | _ + 2 => ⊥

private def FNz : ℕ → Submodule ℤ (ZMod 2)
  | 0 => ⊤
  | _ + 1 => ⊥

private lemma FMq_anti : Antitone FMq := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 => exact le_top
  | 1 => exact bot_le
  | _ + 2 => exact le_rfl

private lemma FNz_anti : Antitone FNz := by
  apply antitone_nat_of_succ_le
  intro n
  match n with
  | 0 => exact bot_le
  | _ + 1 => exact le_rfl

private lemma two_smul_zmod (m : ZMod 2) : (2 : ℤ) • m = 0 := by
  fin_cases m <;> rfl

private lemma tensor_trivial (t : ℚ ⊗[ℤ] ZMod 2) : t = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => rfl
  | tmul q m =>
    have hq : q = (2 : ℤ) • (q / 2) := by
      rw [zsmul_eq_mul]; push_cast; ring
    rw [hq, TensorProduct.smul_tmul, two_smul_zmod, TensorProduct.tmul_zero]
  | add x y hx hy => rw [hx, hy, add_zero]

private noncomputable def phi : ↥(FMq 1) →ₗ[ℤ] ZMod 2 :=
  (Algebra.linearMap ℤ (ZMod 2)).comp
    (LinearEquiv.toSpanNonzeroSingleton ℤ ℚ 1 one_ne_zero).symm.toLinearMap

private lemma phi_one : phi ⟨1, Submodule.mem_span_singleton_self 1⟩ = 1 := by
  have h : (LinearEquiv.toSpanNonzeroSingleton ℤ ℚ 1 one_ne_zero).symm
      ⟨1, Submodule.mem_span_singleton_self 1⟩ = 1 := by
    rw [LinearEquiv.symm_apply_eq, LinearEquiv.toSpanNonzeroSingleton_one]
  show algebraMap ℤ (ZMod 2) ((LinearEquiv.toSpanNonzeroSingleton ℤ ℚ 1 one_ne_zero).symm
    ⟨1, Submodule.mem_span_singleton_self 1⟩) = 1
  rw [h, map_one]

private noncomputable def fM : grPiece FMq 1 →ₗ[ℤ] ZMod 2 :=
  ((FMq 2).comap (FMq 1).subtype).liftQ phi (by
    intro x hx
    have h1 : (x : ℚ) ∈ (⊥ : Submodule ℤ ℚ) := hx
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot ℤ).1 h1)
    rw [LinearMap.mem_ker, hx0, map_zero])

private noncomputable def gN : grPiece FNz 0 →ₗ[ℤ] ZMod 2 :=
  ((FNz 1).comap (FNz 0).subtype).liftQ (FNz 0).subtype (by
    intro x hx
    have h1 : (x : ZMod 2) ∈ (⊥ : Submodule ℤ (ZMod 2)) := hx
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot ℤ).1 h1)
    rw [LinearMap.mem_ker, hx0, map_zero])

private noncomputable def xM : grPiece FMq 1 :=
  Submodule.Quotient.mk (⟨1, Submodule.mem_span_singleton_self 1⟩ : ↥(FMq 1))

private noncomputable def yN : grPiece FNz 0 :=
  Submodule.Quotient.mk (⟨1, Submodule.mem_top⟩ : ↥(FNz 0))

private lemma fM_xM : fM xM = 1 :=
  (Submodule.liftQ_apply _ _ _).trans phi_one

private lemma gN_yN : gN yN = 1 :=
  (Submodule.liftQ_apply _ _ _).trans rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384776.main) := by
  intro h
  obtain ⟨FT, -, -, hk⟩ := h ℤ ℚ (ZMod 2) FMq FNz FMq_anti FNz_anti rfl rfl
  obtain ⟨e⟩ := hk 1
  have hsub : ∀ w : grPiece FT 1, w = 0 := by
    intro w
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have hw : w = 0 := Subtype.ext (tensor_trivial _)
    rw [hw, Submodule.Quotient.mk_zero]
  let z : (fun i : Fin (1 + 1) => grPiece FMq (i : ℕ) ⊗[ℤ] grPiece FNz (1 - (i : ℕ))) 1 :=
    xM ⊗ₜ[ℤ] yN
  have hz : z ≠ 0 := by
    intro h0
    have h1 := congrArg (TensorProduct.lift ((LinearMap.mul ℤ (ZMod 2)).compl₁₂ fM gN)) h0
    rw [map_zero] at h1
    have h2 : TensorProduct.lift ((LinearMap.mul ℤ (ZMod 2)).compl₁₂ fM gN)
        (xM ⊗ₜ[ℤ] yN) = 1 := by
      rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply', fM_xM, gN_yN,
        mul_one]
    exact one_ne_zero (h2.symm.trans h1)
  have hof : DirectSum.of
      (fun i : Fin (1 + 1) => grPiece FMq (i : ℕ) ⊗[ℤ] grPiece FNz (1 - (i : ℕ))) 1 z = 0 := by
    have h3 := congrArg e (hsub (e.symm (DirectSum.of _ 1 z)))
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h3
  apply hz
  have h4 := hof.trans (map_zero (DirectSum.of
    (fun i : Fin (1 + 1) => grPiece FMq (i : ℕ) ⊗[ℤ] grPiece FNz (1 - (i : ℕ))) 1)).symm
  exact DirectSum.of_injective (1 : Fin (1 + 1)) h4
