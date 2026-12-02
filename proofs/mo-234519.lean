import OMAStatements.S_mo_234519

/-!
# The (5,6,7) module is detected on a finite quotient

Witness: a finite permutation group on 12 points. Put the weight vector
`w = (1, 1, -1, -1, 2, -2, 2, -2, 3, -3, 4, -4)` on the points and choose permutations
`σ, τ` with `7 w(j) + 5 w(σ j) + 6 w(τ j) = 0` at every point `j`. These are the twelve
triples `±(1,1,-2)` (twice), `±(2,2,-4)`, `±(2,-4,1)`, `±(3,-3,-1)`, `±(4,-2,-3)`, each a solution
of `7a + 5b + 6c = 0`, whose three coordinate multisets agree, so `σ` and `τ` exist.

`G` is the image of the free group under `true ↦ σ, false ↦ τ`. In the permutation
representation `ρ`, the element `s = 5x + 6y + 7` maps to a matrix with `w ᵥ* ρ(s) = 0`.
If `s * h = 1` in `ℚ[G]`, then `w = w ᵥ* ρ(s) ρ(h) = 0`, a contradiction.
-/

namespace WFP_mo_234519

def σf : Fin 12 → Fin 12 := ![0, 1, 2, 3, 4, 5, 11, 10, 9, 8, 7, 6]
def τf : Fin 12 → Fin 12 := ![5, 7, 4, 6, 11, 10, 0, 2, 3, 1, 9, 8]
def τi : Fin 12 → Fin 12 := ![6, 9, 7, 8, 2, 0, 3, 1, 11, 10, 5, 4]

def σ : Equiv.Perm (Fin 12) := ⟨σf, σf, by decide, by decide⟩
def τ : Equiv.Perm (Fin 12) := ⟨τf, τi, by decide, by decide⟩

def φ : Bool → Equiv.Perm (Fin 12) := fun b => if b then σ else τ

def w : Fin 12 → ℚ := ![1, 1, -1, -1, 2, -2, 2, -2, 3, -3, 4, -4]

def ρ : Equiv.Perm (Fin 12) →* Matrix (Fin 12) (Fin 12) ℚ where
  toFun g := Matrix.of fun i j => if g j = i then 1 else 0
  map_one' := by
    ext i j
    simp [Matrix.one_apply, eq_comm]
  map_mul' g h := by
    ext i j
    simp [Matrix.mul_apply]
    congr

theorem key1 : Matrix.vecMul w ((5 : ℚ) • ρ σ + (6 : ℚ) • ρ τ + (7 : ℚ) • (1 : Matrix (Fin 12) (Fin 12) ℚ)) = 0 := by
  decide +kernel

theorem wne : w ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [w] at this

end WFP_mo_234519


open WFP_mo_234519 in
theorem OMA.solution : type_of% @OMA.S_mo_234519.main := by
  refine ⟨(FreeGroup.lift φ).range, inferInstance, inferInstance, (FreeGroup.lift φ).rangeRestrict,
    MonoidHom.rangeRestrict_surjective _, ?_⟩
  rintro ⟨h, hh⟩
  have h1 := congrArg (MonoidAlgebra.lift ℚ (Matrix (Fin 12) (Fin 12) ℚ) (FreeGroup.lift φ).range
    (ρ.comp (FreeGroup.lift φ).range.subtype)) hh
  simp only [map_mul, map_add, map_one, MonoidAlgebra.lift_single] at h1
  simp [φ] at h1
  have h2 := congrArg (Matrix.vecMul w) h1
  rw [← Matrix.vecMul_vecMul, Matrix.vecMul_one, key1, Matrix.zero_vecMul] at h2
  exact wne h2.symm
