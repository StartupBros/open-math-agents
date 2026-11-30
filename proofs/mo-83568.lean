import OMAStatements.S_mo_83568

open OMA.S_mo_83568

noncomputable section

namespace MO83568

abbrev B := MvPolynomial Unit ℚ
abbrev Rg := ℚ × B

instance decompB : DirectSum.Decomposition (MvPolynomial.homogeneousSubmodule Unit ℚ) :=
  MvPolynomial.decomposition

def M (n : ℕ) : AddSubgroup Rg where
  carrier := {r | r.2.IsHomogeneous n ∧ (n ≠ 0 → r.1 = 0)}
  zero_mem' := ⟨MvPolynomial.isHomogeneous_zero _ _ _, fun _ => rfl⟩
  add_mem' := fun {a b} ha hb => ⟨ha.1.add hb.1, fun h => by simp [ha.2 h, hb.2 h]⟩
  neg_mem' := fun {a} ha => ⟨ha.1.neg, fun h => by simp [ha.2 h]⟩

def φ (n : ℕ) : (MvPolynomial.homogeneousSubmodule Unit ℚ n) →+ M n where
  toFun b := ⟨(0, b.1), (MvPolynomial.mem_homogeneousSubmodule _ _).mp b.2, fun _ => rfl⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

def ψ : ℚ →+ M 0 where
  toFun a := ⟨(a, 0), MvPolynomial.isHomogeneous_zero _ _ _, fun h => absurd rfl h⟩
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp

def dec : Rg →+ DirectSum ℕ (fun n => M n) :=
  (DirectSum.map φ).comp
      ((DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule Unit ℚ)).toAddMonoidHom.comp
        (AddMonoidHom.snd ℚ B))
    + (DirectSum.of (fun n => M n) 0).comp (ψ.comp (AddMonoidHom.fst ℚ B))

lemma coe_map (d : DirectSum ℕ (fun n => MvPolynomial.homogeneousSubmodule Unit ℚ n)) :
    ((DirectSum.coeAddMonoidHom M (DirectSum.map φ d) : Rg)) =
      (0, DirectSum.coeAddMonoidHom (MvPolynomial.homogeneousSubmodule Unit ℚ) d) := by
  induction d using DirectSum.induction_on with
  | zero => simp; rfl
  | of i x => simp [DirectSum.coeAddMonoidHom_of, φ]
  | add x y hx hy => simp only [map_add, hx, hy]; ext <;> simp

instance : DirectSum.Decomposition M :=
  DirectSum.Decomposition.ofAddHom M dec
    (by
      refine AddMonoidHom.ext fun r => ?_
      simp only [dec, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, map_add, coe_map,
        DirectSum.coeAddMonoidHom_of, AddMonoidHom.id_apply, AddMonoidHom.coe_fst,
        AddMonoidHom.coe_snd, AddEquiv.coe_toAddMonoidHom]
      have h2 : DirectSum.coeAddMonoidHom (MvPolynomial.homogeneousSubmodule Unit ℚ)
          (DirectSum.decompose (MvPolynomial.homogeneousSubmodule Unit ℚ) r.2) = r.2 :=
        DirectSum.Decomposition.left_inv (ℳ := MvPolynomial.homogeneousSubmodule Unit ℚ) r.2
      have h2' : DirectSum.coeAddMonoidHom (MvPolynomial.homogeneousSubmodule Unit ℚ)
          (DirectSum.decomposeAddEquiv (MvPolynomial.homogeneousSubmodule Unit ℚ) r.2) = r.2 := h2
      rw [h2']
      ext <;> simp [ψ])
    (by
      refine DirectSum.addHom_ext fun n y => ?_
      obtain ⟨⟨a, p⟩, hp, ha⟩ := y
      have hp' : p ∈ MvPolynomial.homogeneousSubmodule Unit ℚ n :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hp
      simp only [dec, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, DirectSum.coeAddMonoidHom_of,
        AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, AddEquiv.coe_toAddMonoidHom,
        DirectSum.decomposeAddEquiv_apply, AddMonoidHom.id_apply]
      rw [DirectSum.decompose_of_mem _ hp', DirectSum.map_of]
      by_cases hn : n = 0
      · subst hn
        rw [← map_add]
        congr 1
        ext <;> simp [φ, ψ]
      · have : a = 0 := ha hn
        subst this
        simp only [map_zero, add_zero]
        congr 1)

instance : SetLike.GradedMonoid M where
  one_mem := ⟨MvPolynomial.isHomogeneous_one _ _, fun h => absurd rfl h⟩
  mul_mem := by
    intro i j gi gj hi hj
    refine ⟨by simpa using hi.1.mul hj.1, fun h => ?_⟩
    by_cases hi0 : i = 0
    · have hj0 : j ≠ 0 := fun hj0 => h (by simp [hi0, hj0])
      simp [hj.2 hj0]
    · simp [hi.2 hi0]

instance : GradedRing M where

lemma dcB (p : B) (n : ℕ) :
    (DirectSum.decompose (MvPolynomial.homogeneousSubmodule Unit ℚ) p n : B) =
      MvPolynomial.homogeneousComponent n p :=
  MvPolynomial.decomposition.decompose'_apply p n

lemma decomp_coe (r : Rg) (n : ℕ) :
    (DirectSum.decompose M r n : Rg) =
      (if n = 0 then r.1 else 0, MvPolynomial.homogeneousComponent n r.2) := by
  show ((dec r) n : Rg) = _
  simp only [dec, AddMonoidHom.comp_apply, AddMonoidHom.add_apply, AddMonoidHom.coe_fst,
    AddMonoidHom.coe_snd, AddEquiv.coe_toAddMonoidHom, DirectSum.decomposeAddEquiv_apply]
  rw [DirectSum.add_apply, DirectSum.map_apply]
  by_cases hn : n = 0
  · subst hn
    simp only [DirectSum.of_eq_same, φ, ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      AddSubgroup.coe_add, if_true]
    rw [dcB, MvPolynomial.homogeneousComponent_zero]
    ext <;> simp
  · rw [DirectSum.of_eq_of_ne _ _ _ hn]
    simp only [φ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZeroMemClass.coe_zero, add_zero, hn, if_false,
      dcB]


def I1 : Ideal Rg := RingHom.ker (RingHom.fst ℚ B)
def I2 : Ideal Rg := RingHom.ker ((MvPolynomial.constantCoeff (R := ℚ) (σ := Unit)).comp (RingHom.snd ℚ B))

lemma I1_max : I1.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨(a, 0), rfl⟩)

lemma I2_max : I2.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun a => ⟨(0, MvPolynomial.C a), by simp⟩)

lemma I1_hom : I1.IsHomogeneous M := by
  intro i r hr
  rw [decomp_coe]
  simp only [I1, RingHom.mem_ker, RingHom.coe_fst] at hr ⊢
  split_ifs <;> simp [hr]

lemma I2_hom : I2.IsHomogeneous M := by
  intro i r hr
  rw [decomp_coe]
  simp only [I2, RingHom.mem_ker, RingHom.comp_apply, RingHom.coe_snd] at hr ⊢
  rw [MvPolynomial.constantCoeff_eq] at hr ⊢
  rw [MvPolynomial.coeff_homogeneousComponent]
  split_ifs <;> simp [hr]

lemma maxhom {I : Ideal Rg} (hI : I.IsMaximal) (hh : I.IsHomogeneous M) :
    IsMaximalHomogeneous M I :=
  ⟨hh, hI.ne_top, fun _ _ hle hJ => (hI.eq_of_le hJ hle).symm⟩

lemma art : IsArtinianRing (M 0) := by
  let f : M 0 →+* ℚ × ℚ :=
    { toFun := fun x => (x.1.1, MvPolynomial.constantCoeff x.1.2)
      map_one' := by simp
      map_mul' := fun x y => by simp
      map_zero' := by simp
      map_add' := fun x y => by simp }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      simp only [f, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Prod.mk.injEq] at h
      apply Subtype.ext
      apply Prod.ext h.1
      have hx := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr x.2.1
      have hy := (MvPolynomial.mem_homogeneousSubmodule _ _).mpr y.2.1
      have key : ∀ p : B, p ∈ MvPolynomial.homogeneousSubmodule Unit ℚ 0 →
          p = MvPolynomial.C (MvPolynomial.constantCoeff p) := fun p hp => by
        have h0 := MvPolynomial.homogeneousComponent_of_mem (m := 0) hp
        rw [MvPolynomial.homogeneousComponent_zero] at h0
        simpa [MvPolynomial.constantCoeff_eq] using h0.symm
      rw [key _ hx, key _ hy, h.2]
    · rintro ⟨a, c⟩
      exact ⟨⟨(a, MvPolynomial.C c), MvPolynomial.isHomogeneous_C _ _, fun h => absurd rfl h⟩, by simp [f]⟩
  exact (RingEquiv.ofBijective f hf).symm.isArtinianRing

lemma I1_height : I1.height = 0 := by
  have := I1_max.isPrime
  rw [Ideal.height_eq_zero_iff]
  refine ⟨⟨I1_max.isPrime, bot_le⟩, fun q ⟨hq, _⟩ hle => ?_⟩
  intro x hx
  have h1 : ((1 : ℚ), (0 : B)) ∉ I1 := by simp [I1]
  have hmul : ((0 : ℚ), (1 : B)) * ((1 : ℚ), (0 : B)) ∈ q := by
    have : ((0 : ℚ), (1 : B)) * ((1 : ℚ), (0 : B)) = 0 := by ext <;> simp
    rw [this]; exact q.zero_mem
  rcases hq.mem_or_mem hmul with h | h
  · have : x = x * ((0 : ℚ), (1 : B)) := by
      have hx' : x.1 = 0 := hx
      ext <;> simp [hx']
    rw [this]; exact q.mul_mem_left x h
  · exact absurd (hle h) h1

lemma I2_height : 1 ≤ I2.height := by
  have := I2_max.isPrime
  let q : Ideal Rg := RingHom.ker (RingHom.snd ℚ B)
  haveI : q.IsPrime := RingHom.ker_isPrime _
  have hlt : q < I2 := by
    refine lt_of_le_of_ne (fun r hr => by simp_all [q, I2]) fun h => ?_
    have : ((0 : ℚ), (MvPolynomial.X () : B)) ∈ I2 := by simp [I2]
    rw [← h] at this
    simp [q] at this
  have := Ideal.height_add_one_le_of_lt_of_isPrime hlt
  exact le_trans (by simp) this

end MO83568

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83568.main) := fun h => by
  have h := h MO83568.Rg MO83568.M MO83568.art MO83568.I1 MO83568.I2 (MO83568.maxhom MO83568.I1_max MO83568.I1_hom)
    (MO83568.maxhom MO83568.I2_max MO83568.I2_hom)
  have := MO83568.I2_height
  rw [← h, MO83568.I1_height] at this
  simp at this
