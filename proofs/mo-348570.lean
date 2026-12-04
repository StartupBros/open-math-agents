import OMAStatements.S_mo_348570
import Mathlib.Probability.Distributions.Beta
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Cast

section
open scoped BigOperators
namespace OMA.S_mo_348570

open MeasureTheory Set

private theorem betaKernel (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun t : ℝ => t ^ a * (1-t) ^ b) volume 0 1 ∧
    (∫ t : ℝ in 0..1, t ^ a * (1-t) ^ b) = ProbabilityTheory.beta (a+1) (b+1) := by
  let f := fun t : ℝ => (t : ℂ) ^ ((a+1 : ℝ) - (1:ℂ)) * (1-(t:ℂ)) ^ ((b+1 : ℝ) - (1:ℂ))
  have hf : IntervalIntegrable f volume 0 1 := Complex.betaIntegral_convergent (by simp; linarith) (by simp; linarith)
  have he : (Ioo 0 1).EqOn (fun t : ℝ => t^a * (1-t)^b) (fun t => RCLike.re (f t)) := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := ht
    simp only [f, Complex.ofReal_add, Complex.ofReal_one, add_sub_cancel_right]
    rw [show (1:ℂ)-(t:ℂ) = ((1-t:ℝ):ℂ) by simp, ← Complex.ofReal_cpow h₁.le, ← Complex.ofReal_cpow (sub_nonneg.mpr h₂.le)]
    simp
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)] at hf ⊢
    exact IntegrableOn.congr_fun hf.re he.symm measurableSet_Ioo
  · rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num) he, intervalIntegral.intervalIntegral_re hf,
        ProbabilityTheory.beta_eq_betaIntegralReal _ _ (by linarith) (by linarith)]
    rfl

noncomputable def coeff (n k : ℕ) (α β : ℝ) :=
  Ring.choose ((n : ℝ)+α) k * Ring.choose ((n : ℝ)+β) (n-k) * (-1:ℝ)^(n-k)

theorem shifted_moment (n r : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    (∫ t : ℝ in 0..1, t^r * t^β * (1-t)^α * jacobiValue n α β (2*t-1)) =
    ∑ k ∈ Finset.range (n+1), coeff n k α β *
      ProbabilityTheory.beta (β+k+r+1) (α+((n-k:ℕ):ℝ)+1) := by
  let F := fun k (t:ℝ) => coeff n k α β * (t^(β+(k:ℝ)+(r:ℝ)) * (1-t)^(α+((n-k:ℕ):ℝ)))
  have h (k : ℕ) := betaKernel (β+(k:ℝ)+(r:ℝ)) (α+((n-k:ℕ):ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) r]) (by linarith [Nat.cast_nonneg (α := ℝ) (n-k)])
  calc
    _ = ∫ t : ℝ in 0..1, ∑ k ∈ Finset.range (n+1), F k t := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro t ht
      obtain ⟨h₁,h₂⟩ := ht
      simp only [jacobiValue, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [F, coeff, Real.rpow_add h₁, Real.rpow_add (sub_pos.mpr h₂), Real.rpow_natCast]
      rw [show (2*t-1-1)/2 = (-1)*(1-t) by ring, show (2*t-1+1)/2 = t by ring, mul_pow]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (f := F) (fun k _ => (h k).1.const_mul _)]
      apply Finset.sum_congr rfl
      intro k _
      simp only [F, intervalIntegral.integral_const_mul, (h k).2]

theorem jacobi_moment_beta (n r : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    (∫ z : ℝ in (-1)..1, ((z+1)/2)^r * jacobiWeight α β z * jacobiValue n α β z) =
      2 * ((2:ℝ)^α * (2:ℝ)^β) * ∑ k ∈ Finset.range (n+1), coeff n k α β *
        ProbabilityTheory.beta (β+k+r+1) (α+((n-k:ℕ):ℝ)+1) := by
  let f := fun z : ℝ => ((z+1)/2)^r * jacobiWeight α β z * jacobiValue n α β z
  have hs := intervalIntegral.smul_integral_comp_mul_sub (a := (0:ℝ)) (b := 1) f 2 1
  norm_num only [mul_zero, zero_sub, mul_one, show (2:ℝ)-1=1 by norm_num, smul_eq_mul] at hs
  change (∫ z : ℝ in (-1)..1, f z) = _
  rw [← hs]
  have he : (∫ t : ℝ in 0..1, f (2*t-1)) = ((2:ℝ)^α * (2:ℝ)^β) *
      ∫ t : ℝ in 0..1, t^r * t^β * (1-t)^α * jacobiValue n α β (2*t-1) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
    intro t ht
    obtain ⟨h₁,h₂⟩ := ht
    change ((2*t-1+1)/2)^r * ((1-(2*t-1))^α * (1+(2*t-1))^β) * jacobiValue n α β (2*t-1) = _
    simp only [show (2*t-1+1)/2 = t by ring,
      show 1-(2*t-1) = 2*(1-t) by ring, show 1+(2*t-1) = 2*t by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr h₂.le),
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) h₁.le]
    ring
  rw [he, shifted_moment n r α β ha hb]
  ring

end OMA.S_mo_348570
end

section
namespace OMA.S_mo_348570
open Real ProbabilityTheory

private theorem chooseGamma (x : ℝ) (hx : -1 < x) (k : ℕ) :
    Ring.choose (x+k) k = Gamma (x+k+1) / ((k.factorial:ℝ)*Gamma (x+1)) := by
  have hG := (Gamma_pos_of_pos (show 0 < x+1 by linarith)).ne'
  induction k with
  | zero => simp [hG]
  | succ k ih =>
    have h := Ring.choose_smul_choose (x+(k:ℝ)+1) (n := k+1) (k := 1) (by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_succ, Ring.choose_one_right,
      Nat.cast_zero, zero_add, add_sub_cancel_right, Nat.add_sub_cancel] at h
    rw [ih] at h
    rw [Nat.cast_succ, ← add_assoc, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
      Gamma_add_one (s := x+(k:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) k])]
    field_simp [hG] at h ⊢
    linear_combination h

/-- Forward differences of a factorial-normalized rising product, with the zero tail included. -/
theorem diff_choose (n r : ℕ) (x : ℝ) :
    (fwdDiff (1:ℝ))^[n] (fun y : ℝ => Ring.choose y r) x =
      if n ≤ r then Ring.choose x (r-n) else 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', fwdDiff]
    change (fwdDiff (1:ℝ))^[n] _ (x+1) - (fwdDiff (1:ℝ))^[n] _ x = _
    rw [ih, ih]
    by_cases h : n < r
    · have he : r-n = (r-(n+1))+1 := by omega
      simp [h.le, show n+1 ≤ r by omega, he, Ring.choose_succ_succ]
    · rcases eq_or_lt_of_le (Nat.le_of_not_gt h) with hr|hr
      · subst r; simp
      · simp [Nat.not_le_of_gt hr, show ¬n+1 ≤ r by omega]

private theorem sum_choose (n r : ℕ) (x : ℝ) :
    (∑ k ∈ Finset.range (n+1), (-1:ℝ)^(n-k) * (n.choose k:ℝ) * Ring.choose (x+k) r) =
      if n ≤ r then Ring.choose x (r-n) else 0 := by
  rw [← diff_choose, fwdDiff_iter_eq_sum_shift]
  simp [zsmul_eq_mul]

noncomputable def common (n r : ℕ) (α β : ℝ) :=
  Gamma (α+n+1) * Gamma (β+n+1) * (r.factorial:ℝ) /
    ((n.factorial:ℝ) * Gamma ((β+r+1)+(α+n+1)))

private theorem cancelTerm (n r k : ℕ) (hk : k ≤ n) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    coeff n k α β * beta (β+k+r+1) (α+((n-k:ℕ):ℝ)+1) =
    common n r α β * ((-1:ℝ)^(n-k) * (n.choose k:ℝ) * Ring.choose ((β+r)+k) r) := by
  have hnk : ((n-k:ℕ):ℝ) + k = n := by exact_mod_cast Nat.sub_add_cancel hk
  have hα : -1 < α+((n-k:ℕ):ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) (n-k)]
  have hβ : -1 < β+(k:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have h₁ := chooseGamma _ hα k
  have h₂ := chooseGamma _ hβ (n-k)
  have h₃ := chooseGamma _ hβ r
  rw [show α+((n-k:ℕ):ℝ)+k = n+α by linarith] at h₁
  rw [show β+(k:ℝ)+((n-k:ℕ):ℝ) = n+β by linarith] at h₂
  have hf : (n.choose k:ℝ) * (k.factorial:ℝ) * ((n-k).factorial:ℝ) = n.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  unfold coeff common beta
  rw [h₁,h₂,show β+(r:ℝ)+k = β+k+r by ring,h₃,show β+(k:ℝ)+r+1+(α+((n-k:ℕ):ℝ)+1) = β+r+1+(α+n+1) by linarith,
    add_comm (n:ℝ) α, add_comm (n:ℝ) β]
  have ga := (Gamma_pos_of_pos (show 0 < α+((n-k:ℕ):ℝ)+1 by linarith)).ne'
  have gb := (Gamma_pos_of_pos (show 0 < β+(k:ℝ)+1 by linarith)).ne'
  have gd := (Gamma_pos_of_pos (show 0 < β+(r:ℝ)+1+(α+n+1) by linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) r])).ne'
  field_simp [ga,gb,gd]
  rw [← hf]
  ring


theorem beta_sum_closed (n r : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    (∑ k ∈ Finset.range (n+1), coeff n k α β * beta (β+k+r+1) (α+((n-k:ℕ):ℝ)+1)) =
      (r.choose n : ℝ) * beta (β+r+1) (α+n+1) := by
  simp_rw [Finset.sum_congr rfl (fun k (hk : k ∈ Finset.range (n+1)) =>
    cancelTerm n r k (by simpa using hk) α β ha hb), ← Finset.mul_sum, sum_choose]
  by_cases h : n ≤ r
  · rw [if_pos h]
    have hc := chooseGamma (β+n) (by linarith [Nat.cast_nonneg (α := ℝ) n]) (r-n)
    have hn : (n:ℝ)+((r-n:ℕ):ℝ) = r := by exact_mod_cast Nat.add_sub_of_le h
    rw [show β+(n:ℝ)+((r-n:ℕ):ℝ) = β+r by linarith] at hc
    rw [hc,common,beta]
    have hg := (Gamma_pos_of_pos (show 0 < β+(n:ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    have gd := (Gamma_pos_of_pos (show 0 < β+(r:ℝ)+1+(α+n+1) by linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) r])).ne'
    have hf : (r.choose n:ℝ) * (n.factorial:ℝ) * ((r-n).factorial:ℝ) = r.factorial := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial h
    field_simp [hg,gd]
    rw [← hf]
    ring
  · simp [h, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge h)]

theorem shifted_moment_closed (n r : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    (∫ t : ℝ in 0..1, t^r * t^β * (1-t)^α * jacobiValue n α β (2*t-1)) =
      (r.choose n:ℝ) * beta (β+r+1) (α+n+1) := by
  rw [shifted_moment n r α β ha hb, beta_sum_closed n r α β ha hb]

theorem jacobi_moment_closed (n r : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    (∫ z : ℝ in (-1)..1, ((z+1)/2)^r * jacobiWeight α β z * jacobiValue n α β z) =
      2 * ((2:ℝ)^α * (2:ℝ)^β) * ((r.choose n:ℝ) * beta (β+r+1) (α+n+1)) := by
  rw [jacobi_moment_beta n r α β ha hb, beta_sum_closed n r α β ha hb]

theorem shifted_orthogonality {n r : ℕ} (hr : r < n) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    (∫ t : ℝ in 0..1, t^r * t^β * (1-t)^α * jacobiValue n α β (2*t-1)) = 0 := by
  simp [shifted_moment_closed n r α β ha hb, Nat.choose_eq_zero_of_lt hr]

end OMA.S_mo_348570
end

section
namespace JacobiMinors

noncomputable def c (k : ℕ) : ℝ := (-1 : ℝ)^k / ((2*k+1).factorial : ℝ)

theorem c_ne (k : ℕ) : c k ≠ 0 := by
  unfold c
  exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

theorem c_step (k : ℕ) : c (k+1) * ((2*(k:ℝ)+3)*(2*k+2)) = - c k := by
  unfold c
  rw [show 2*(k+1)+1 = (2*k+1)+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
  push_cast
  field_simp
  ring

theorem factorial_ratio (n : ℕ) :
    c (n+1)^2 / (c n * c (n+2)) =
      ((2*(n:ℝ)+5)*(2*n+4))/((2*n+3)*(2*n+2)) := by
  have h := c_step n
  have g := c_step (n+1)
  push_cast at g
  have g' : c (n+2) * ((2*(n:ℝ)+5)*(2*n+4)) = - c (n+1) := by linear_combination g
  apply (div_eq_div_iff (mul_ne_zero (c_ne _) (c_ne _)) (by positivity)).2
  linear_combination c (n+1) * h - c n * g'

/-- u and v are m_(n+1)/m_n and m_(n+2)/m_n. Only the symmetric
second moment is required, and only after the first minor enforces symmetry. -/
theorem parameters_of_minors (n : ℕ) (α β u v : ℝ) (ha : -1 < α) (hb : -1 < β)
    (mean : u = ((n:ℝ)+1) * ((β-α)/(2*n+α+β+2)))
    (second : α = β → v = (((n:ℝ)+1)*(n+2)/2) / (2*n+2*α+3))
    (minor₁ : c n * (c (n+1) * (-2) * u) = 0)
    (minor₂ : c n * c (n+2) * (4*v + ((n:ℝ)+2)*(n+1)) =
      c (n+1)^2 * ((n:ℝ)+1)^2) : α = 0 ∧ β = 0 := by
  have hn : 0 ≤ (n:ℝ) := by positivity
  have h1 : (n:ℝ)+1 ≠ 0 := by positivity
  have h2 : (n:ℝ)+2 ≠ 0 := by positivity
  have hu : u = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp minor₁).resolve_left (c_ne _))).resolve_left
    (mul_ne_zero (c_ne _) (by norm_num))
  rw [mean] at hu
  have hd : 2*(n:ℝ)+α+β+2 ≠ 0 := by linarith
  have he : α = β := by
    have hz := (div_eq_zero_iff.mp ((mul_eq_zero.mp hu).resolve_left h1)).resolve_right hd
    linarith
  subst β
  have hv := second rfl
  have hc := (div_eq_iff (mul_ne_zero (c_ne n) (c_ne (n+2)))).mp (factorial_ratio n)
  rw [hc] at minor₂
  have hm : 4*v + ((n:ℝ)+2)*(n+1) =
      ((2*(n:ℝ)+5)*(2*n+4))/((2*n+3)*(2*n+2)) * (n+1)^2 := by
    apply mul_left_cancel₀ (mul_ne_zero (c_ne n) (c_ne (n+2)))
    linear_combination minor₂
  rw [hv] at hm
  have hs : 2*(n:ℝ)+2*α+3 ≠ 0 := by linarith
  field_simp [hs] at hm
  have eq : 4 / (2*((n:ℝ)+α)+3) * (2*n+3) = 4 := by
    apply mul_left_cancel₀ h2
    linear_combination hm
  have hd' : 2*((n:ℝ)+α)+3 ≠ 0 := by linarith
  field_simp [hd'] at eq
  have hz : α = 0 := by linarith
  exact ⟨hz,hz⟩


open MvPolynomial
abbrev Bivar := MvPolynomial (Fin 2) ℝ

noncomputable def deg (i j : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 i + Finsupp.single 1 j

private theorem mono_term (z : ℝ) (a b d : ℕ) :
    ((X 0 : Bivar)^2)^a * ((X 1)^2)^b * (C (-2*z) * X 0 * X 1)^d =
    monomial (deg (2*a+d) (2*b+d)) ((-2*z)^d) := by
  simp only [X, C_apply, monomial_pow, monomial_mul, one_pow, mul_one, one_mul, zero_add]
  congr 1
  simp [deg, Nat.mul_comm, add_comm, add_left_comm, add_assoc]

/-- Coefficient of the truncation through k=N. Here a,b,d count x²,y²,−2xyz. -/
theorem sinc_poly_coeff (N i j : ℕ) (z : ℝ) :
    coeff (deg i j) (∑ k ∈ Finset.range (N+1), C (c k) *
      ((X 0 : Bivar)^2 + X 1^2 + C (-2*z)*X 0*X 1)^k) =
    ∑ k ∈ Finset.range (N+1), c k * ∑ m ∈ Finset.range (k+1),
      ∑ a ∈ Finset.range (m+1),
        (if deg (2*a+(k-m)) (2*(m-a)+(k-m)) = deg i j then (-2*z)^(k-m) else 0) *
          (m.choose a : ℝ) * (k.choose m : ℝ) := by
  simp only [coeff_sum, coeff_C_mul]
  congr 1
  funext k
  congr 1
  rw [add_pow]
  simp only [coeff_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [add_pow]
  simp only [Finset.sum_mul, coeff_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [show (((X 0 : Bivar)^2)^a * (X 1^2)^(m-a) * ↑(m.choose a) *
    (C (-2*z)*X 0*X 1)^(k-m) * ↑(k.choose m)) =
    C ((m.choose a : ℝ)*(k.choose m : ℝ)) *
    (((X 0)^2)^a * (X 1^2)^(m-a) * (C (-2*z)*X 0*X 1)^(k-m)) by
      simp only [map_mul, map_natCast]; ring, mono_term, coeff_C_mul, coeff_monomial]
  ring

end JacobiMinors
end

section
namespace JacobiKernel
open MeasureTheory Set
noncomputable def c (k : ℕ) : ℝ := (-1 : ℝ)^k / ((2*k+1).factorial : ℝ)
abbrev q (x y z : ℝ) := x^2+y^2-2*x*y*z

theorem sinc_sqrt_hasSum {u : ℝ} (hu : 0 ≤ u) :
    HasSum (fun k => c k * u^k) (Real.sinc (Real.sqrt u)) := by
  rcases hu.eq_or_lt with h | h
  · subst u
    rw [Real.sqrt_zero, Real.sinc_zero]
    convert (hasSum_ite_eq (0 : ℕ) (1 : ℝ)) using 1
    funext k
    by_cases hk : k = 0 <;> simp [hk, c]
  · let r := Real.sqrt u
    have hr : r ≠ 0 := (Real.sqrt_pos.2 h).ne'
    rw [Real.sinc_of_ne_zero hr]
    have term (k : ℕ) : (-1 : ℝ)^k * r^(2*k+1) / ((2*k+1).factorial : ℝ) / r = c k * u^k := by
      rw [pow_succ, pow_mul, show r^2 = u from Real.sq_sqrt hu]
      unfold c
      field_simp [hr]
    simpa only [term] using (Real.hasSum_sin r).div_const r

private theorem bounds {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ∈ Icc (-1) 1) :
    0 ≤ q x y z ∧ q x y z ≤ (x+y)^2 := by
  have h := mul_nonneg hx hy
  constructor <;> dsimp [q]
  · nlinarith [sq_nonneg (x-y), mul_nonneg h (sub_nonneg.mpr hz.2)]
  · nlinarith [mul_nonneg h (show 0 ≤ z+1 by linarith [hz.1])]

theorem kernel_hasSum {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ∈ Icc (-1) 1) :
    HasSum (fun k => c k * q x y z ^ k) (Real.sinc (Real.sqrt (q x y z))) :=
  sinc_sqrt_hasSum (bounds hx hy hz).1

theorem kernel_summable_abs {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : z ∈ Icc (-1) 1) :
    Summable (fun k => |c k * q x y z ^ k|) := (kernel_hasSum hx hy hz).summable.abs

theorem weighted_kernel_hasSum {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {w : ℝ → ℝ}
    (hw : IntervalIntegrable w volume (-1) 1) :
    HasSum (fun k => ∫ z in (-1 : ℝ)..1, w z * (c k * q x y z ^ k))
      (∫ z in (-1 : ℝ)..1, w z * Real.sinc (Real.sqrt (q x y z))) := by
  let B := fun k : ℕ => |c k * ((x+y)^2)^k|
  have hB : Summable B := (sinc_sqrt_hasSum (sq_nonneg (x+y))).summable.abs
  have mem : ∀ {z : ℝ}, z ∈ uIoc (-1 : ℝ) 1 → z ∈ Icc (-1 : ℝ) 1 := by
    rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact fun hz => ⟨hz.1.le, hz.2⟩
  apply intervalIntegral.hasSum_integral_of_dominated_convergence (fun k z => |w z| * B k)
  · intro k
    exact hw.aestronglyMeasurable_restrict_uIoc.mul
      (show Continuous (fun z => c k * q x y z ^ k) by unfold q; fun_prop).aestronglyMeasurable
  · intro k
    apply Filter.Eventually.of_forall
    intro z hz
    obtain ⟨h0,h1⟩ := bounds hx hy (mem hz)
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg h0, B, abs_of_nonneg (sq_nonneg (x+y))]
    gcongr
  · exact Filter.Eventually.of_forall fun z _ => hB.mul_left |w z|
  · simpa only [tsum_mul_left] using hw.abs.mul_const (∑' k, B k)
  · exact Filter.Eventually.of_forall fun z hz => (kernel_hasSum hx hy (mem hz)).mul_left (w z)

end JacobiKernel
end

section
open Filter Set FormalMultilinearSeries
open scoped Topology

namespace JacobiRays

/-- A scalar series that sums to zero on every positive ray parameter has no nonzero coefficient. -/
theorem coeff_zero_of_pos_sum {a : ℕ → ℝ}
    (h : ∀ t : ℝ, 0 < t → HasSum (fun k => a k * t^k) 0) : a = 0 := by
  let p := ofScalars ℝ a
  have hs : Summable a := by simpa using (h 1 one_pos).summable
  have hr : (1 : ENNReal) ≤ p.radius := by
    simpa [p, ofScalars_norm] using
      (p.le_radius_of_summable (r := (1 : NNReal)) (by simpa [p, ofScalars_norm, Real.norm_eq_abs] using hs.abs))
  have hp := (p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)).hasFPowerSeriesAt
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), p.sum t = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    change ofScalarsSum a t = 0
    simpa only [ofScalars_sum_eq, smul_eq_mul] using (h t ht).tsum_eq
  have hf : ∃ᶠ t in 𝓝[≠] (0 : ℝ), p.sum t = 0 :=
    he.frequently.filter_mono (nhdsWithin_mono 0 (fun _ h' => ne_of_gt h'))
  have hz := hp.locally_zero_iff.mp (hp.analyticAt.frequently_zero_iff_eventually_zero.mp hf)
  exact (ofScalars_series_eq_zero ℝ).mp hz

/-- On positive input coordinates and positive dilations, vanishing of the analytic cross-product
series forces its polynomial coefficients to vanish. No smoothness at all is needed for the factors. -/
theorem polynomial_coeff_zero {σ : Type*} (P : ℕ → MvPolynomial σ ℝ)
    (h : ∀ (x : σ → ℝ), (∀ i, 0 < x i) → ∀ t : ℝ, 0 < t →
      HasSum (fun k => MvPolynomial.eval x (P k) * t^k) 0) (k : ℕ) : P k = 0 := by
  apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite 0)
  intro x hx
  have hcoef := coeff_zero_of_pos_sum (h x (fun i => hx i (Set.mem_univ i)))
  simpa using congrFun hcoef k

open MvPolynomial

private noncomputable def convolution {σ : Type*} (P Q : ℕ → MvPolynomial σ ℝ) (n : ℕ) :=
  ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, P ij.1 * Q ij.2

private theorem eval_convolution_sum {σ : Type*} (P Q : ℕ → MvPolynomial σ ℝ)
    (x : σ → ℝ) (t A B : ℝ)
    (ha : HasSum (fun k => eval x (P k) * t^k) A)
    (hb : HasSum (fun k => eval x (Q k) * t^k) B) :
    HasSum (fun k => eval x (convolution P Q k) * t^k) (A*B) := by
  let f := fun k => eval x (P k) * t^k
  let g := fun k => eval x (Q k) * t^k
  have hf : Summable (fun k => ‖f k‖) := by simpa [f, Real.norm_eq_abs] using ha.summable.abs
  have hg : Summable (fun k => ‖g k‖) := by simpa [g, Real.norm_eq_abs] using hb.summable.abs
  have he : (fun k => eval x (convolution P Q k) * t^k) =
      (fun k => ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, f ij.1 * g ij.2) := by
    funext k
    simp only [convolution, map_sum, map_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    simp only [f,g,← hs,pow_add]; ring
  rw [he, ← ha.tsum_eq, ← hb.tsum_eq]
  exact (tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf hg).symm ▸
    (summable_sum_mul_antidiagonal_of_summable_norm' hf ha.summable hg hb.summable).hasSum

/-- Evaluating formal series on each positive ray is enough: one does not need a separate
multivariable analytic extension or any derivative of the unknown factors. -/
theorem cross_coefficients {σ : Type*} (P Q R S : ℕ → MvPolynomial σ ℝ)
    (h : ∀ (x : σ → ℝ), (∀ i, 0 < x i) → ∀ t : ℝ, 0 < t →
       ∃ A B C D : ℝ, HasSum (fun k => eval x (P k) * t^k) A ∧
        HasSum (fun k => eval x (Q k) * t^k) B ∧ HasSum (fun k => eval x (R k) * t^k) C ∧
        HasSum (fun k => eval x (S k) * t^k) D ∧ A*B = C*D) (n : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, P ij.1 * Q ij.2) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, R ij.1 * S ij.2 := by
  change convolution P Q n = convolution R S n
  apply sub_eq_zero.mp
  apply polynomial_coeff_zero (fun k => convolution P Q k - convolution R S k) _ n
  intro x hx t ht
  obtain ⟨A,B,C,D,ha,hb,hc,hd,eq⟩ := h x hx t ht
  simpa only [map_sub, sub_mul, eq, sub_self] using
    (eval_convolution_sum P Q x t A B ha hb).sub (eval_convolution_sum R S x t C D hc hd)

/-- Place the two original coordinates in one row and one column of a four-point test. -/
def coord (i j : Bool) : Fin 2 → Sum Bool Bool := ![Sum.inl i, Sum.inr j]

noncomputable def atPair (P : ℕ → MvPolynomial (Fin 2) ℝ) (i j : Bool) (k : ℕ) :=
  rename (coord i j) (P k)

/-- A rank-one kernel on the open positive quadrant forces its polynomial determinant on each
scale to vanish. With the dilation √t, a kernel polynomial of total degree 2k scales by t^k. -/
theorem positive_ray_separable (K : ℝ → ℝ → ℝ) (P : ℕ → MvPolynomial (Fin 2) ℝ)
    (series : ∀ (v : Fin 2 → ℝ), (∀ i, 0 < v i) → ∀ t : ℝ, 0 < t →
      HasSum (fun k => eval v (P k) * t^k) (K (Real.sqrt t*v 0) (Real.sqrt t*v 1)))
    (sep : ∃ f g : ℝ → ℝ, ∀ x y, 0 < x → 0 < y → K x y = f x * g y) (n : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, atPair P false false ij.1 * atPair P true true ij.2) =
     ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, atPair P false true ij.1 * atPair P true false ij.2 := by
  obtain ⟨f,g,hfg⟩ := sep
  apply cross_coefficients
  intro x hx t ht
  let X := fun i : Bool => Real.sqrt t * x (.inl i)
  let Y := fun j : Bool => Real.sqrt t * x (.inr j)
  have posX (i : Bool) : 0 < X i := mul_pos (Real.sqrt_pos.2 ht) (hx _)
  have posY (j : Bool) : 0 < Y j := mul_pos (Real.sqrt_pos.2 ht) (hx _)
  have hs (i j : Bool) : HasSum (fun k => eval x (atPair P i j k) * t^k) (K (X i) (Y j)) := by
    simpa [atPair, eval_rename, X, Y, coord, Function.comp_def] using
      series (x ∘ coord i j) (fun l => hx _) t ht
  refine ⟨_,_,_,_,hs false false,hs true true,hs false true,hs true false,?_⟩
  simp only [hfg _ _ (posX _) (posY _)]
  ring

end JacobiRays
end

section
namespace JacobiWeightedRays
open MeasureTheory MvPolynomial JacobiKernel
abbrev Poly := MvPolynomial (Fin 2) ℝ
noncomputable def moment (w : ℝ → ℝ) (j : ℕ) := ∫ z in (-1 : ℝ)..1, w z * z^j
noncomputable def basis (k j : ℕ) : Poly :=
  C (c k * (k.choose j : ℝ)) * (C (-2) * X 0 * X 1)^j * (X 0^2 + X 1^2)^(k-j)
noncomputable def P (w : ℝ → ℝ) (k : ℕ) : Poly :=
  ∑ j ∈ Finset.range (k+1), C (moment w j) * basis k j
noncomputable def K (w : ℝ → ℝ) (x y : ℝ) :=
  ∫ z in (-1 : ℝ)..1, w z * Real.sinc (Real.sqrt (q x y z))

private theorem expand_term (v : Fin 2 → ℝ) (k : ℕ) (w : ℝ → ℝ) (z : ℝ) :
    w z * (c k * q (v 0) (v 1) z ^ k) =
    ∑ j ∈ Finset.range (k+1), (w z * z^j) * eval v (basis k j) := by
  rw [show q (v 0) (v 1) z = (-2 * v 0 * v 1 * z) + (v 0^2 + v 1^2) by unfold q; ring,
    add_pow, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [basis, map_mul, map_add, map_pow, eval_C, eval_X, mul_pow]
  ring

theorem eval_P {w : ℝ → ℝ} (hw : IntervalIntegrable w volume (-1) 1) (v : Fin 2 → ℝ) (k : ℕ) :
    eval v (P w k) = ∫ z in (-1 : ℝ)..1, w z * (c k * q (v 0) (v 1) z ^ k) := by
  simp_rw [expand_term v k w]
  rw [intervalIntegral.integral_finsetSum]
  · simp [P, moment, intervalIntegral.integral_mul_const]
  · intro j _
    exact (hw.mul_continuousOn (continuous_id.pow j).continuousOn).mul_const _

theorem ray_hasSum {w : ℝ → ℝ} (hw : IntervalIntegrable w volume (-1) 1)
    (v : Fin 2 → ℝ) (hv : ∀ i, 0 < v i) (t : ℝ) (ht : 0 < t) :
    HasSum (fun k => eval v (P w k) * t^k) (K w (Real.sqrt t*v 0) (Real.sqrt t*v 1)) := by
  have scale (z : ℝ) : q (Real.sqrt t*v 0) (Real.sqrt t*v 1) z = q (v 0) (v 1) z * t := by
    unfold q
    linear_combination (v 0^2 + v 1^2 - 2*v 0*v 1*z) * Real.sq_sqrt ht.le
  have e (k : ℕ) : (∫ z in (-1 : ℝ)..1, w z * (c k * q (Real.sqrt t*v 0) (Real.sqrt t*v 1) z ^ k)) = eval v (P w k) * t^k := by
    simp_rw [scale, mul_pow, ← mul_assoc]
    rw [intervalIntegral.integral_mul_const, eval_P hw]
    simp only [mul_assoc]
  simpa only [e, K] using weighted_kernel_hasSum
    (mul_nonneg (Real.sqrt_nonneg t) (hv 0).le) (mul_nonneg (Real.sqrt_nonneg t) (hv 1).le) hw

open JacobiRays in
theorem determinant {w : ℝ → ℝ} (hw : IntervalIntegrable w volume (-1) 1)
    (sep : ∃ f g : ℝ → ℝ, ∀ x y, 0 < x → 0 < y → K w x y = f x * g y) (n : ℕ) :
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, atPair (P w) false false ij.1 * atPair (P w) true true ij.2) =
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, atPair (P w) false true ij.1 * atPair (P w) true false ij.2 :=
  positive_ray_separable (K w) (P w) (ray_hasSum hw) sep n

/-- At the first possibly nonzero moment, only the pure mixed power survives. -/
theorem first_layer {w : ℝ → ℝ} {n : ℕ} (h : ∀ j < n, moment w j = 0) :
    P w n = C (moment w n * c n) * (C (-2) * X 0 * X 1)^n := by
  unfold P
  rw [Finset.sum_range_succ]
  have hz : (∑ j ∈ Finset.range n, C (moment w j) * basis n j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [h j (Finset.mem_range.mp hj)]
  rw [hz, zero_add]
  simp [basis, mul_assoc]

theorem eval_P_moments (w : ℝ → ℝ) (v : Fin 2 → ℝ) (k : ℕ) :
    eval v (P w k) = c k * ∑ d ∈ Finset.range (k+1),
      (k.choose d : ℝ) * (v 0^2 + v 1^2)^(k-d) * (-2 * v 0 * v 1)^d * moment w d := by
  simp only [P, basis, map_sum, map_mul, map_add, map_pow, eval_C, eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring

end JacobiWeightedRays
end

section
namespace JacobiLow

/-- Dilation-order convolution, evaluated at fixed positive spatial coordinates. -/
noncomputable def conv (a b : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range (k+1), a i * b (k-i)

/-- Remove the common initial n zero coefficients before using either low minor. -/
theorem shifted_conv (u v : ℕ → ℝ) (n d : ℕ)
    (hu : ∀ i < n, u i = 0) (hv : ∀ i < n, v i = 0) :
    conv u v (2*n+d) = conv (fun i => u (n+i)) (fun i => v (n+i)) d := by
  unfold conv
  rw [show 2*n+d+1=n+((d+1)+n) by omega, Finset.sum_range_add]
  have first : (∑ i ∈ Finset.range n, u i * v (2*n+d-i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hu i (Finset.mem_range.mp hi), zero_mul]
  rw [first, zero_add, Finset.sum_range_add]
  have last : (∑ i ∈ Finset.range n, u (n+(d+1+i)) * v (2*n+d-(n+(d+1+i)))) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hv _ (by have := Finset.mem_range.mp hi; omega), mul_zero]
  rw [last, add_zero]
  apply Finset.sum_congr rfl
  intro i hi
  rw [show 2*n+d-(n+i) = n+(d-i) by have := Finset.mem_range.mp hi; omega]

/-- Evaluate the dilation determinant at x,u and y,v = 1,2.  The inputs are the
first three scale coefficients after the common spatial monomial and leading scale
power have been divided out. In the symmetric case the term odd in z is zero. -/
theorem two_grid_minors (H : ℝ → ℝ → ℕ → ℝ) (a b c l u v : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
    (zeroth : ∀ x y : ℝ, H x y 0 = a)
    (first : ∀ x y : ℝ, H x y 1 = b * (l*(x^2+y^2)-2*u*x*y))
    (second : u=0 → ∀ x y : ℝ, H x y 2 = c * (l*(l+1)/2*(x^2+y^2)^2+4*v*(x*y)^2))
    (cross : ∀ j : ℕ, conv (H 1 1) (H 2 2) j = conv (H 1 2) (H 2 1) j) :
    u=0 ∧ a*c*(l*(l+1)+4*v) = b^2*l^2 := by
  have h := cross 1
  norm_num [conv, Finset.sum_range_succ, zeroth, first] at h
  have hu0 : a*b*u=0 := by linear_combination (-1/2:ℝ)*h
  have hu := (mul_eq_zero.mp hu0).resolve_left (mul_ne_zero ha hb)
  have d := cross 2
  norm_num [conv, Finset.sum_range_succ, zeroth, first, second hu, hu] at d
  refine ⟨hu,?_⟩
  linear_combination (1/9:ℝ)*d

/-- The kth kernel coefficient divided by c_k, expressed as a binomial in the moments. -/
noncomputable def momCore (m : ℕ → ℝ) (k : ℕ) (s p : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * s^(k-j) * p^j * m j

private theorem zero_prefix (m : ℕ → ℝ) (n k : ℕ) (s p : ℝ) (h : ∀ j < n, m j=0) :
    (∑ j ∈ Finset.range n, (k.choose j : ℝ) * s^(k-j) * p^j * m j) = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  rw [h j (Finset.mem_range.mp hj), mul_zero]

theorem momCore_lt (m : ℕ → ℝ) (n k : ℕ) (s p : ℝ) (h : ∀ j < n, m j=0) (hk : k<n) :
    momCore m k s p=0 := zero_prefix _ _ _ _ _ (fun j hj => h _ (by omega))

theorem momCore_at (m : ℕ → ℝ) (n : ℕ) (s p : ℝ) (h : ∀ j < n, m j=0) :
    momCore m n s p = p^n * m n := by
  simp [momCore, Finset.sum_range_succ, zero_prefix m n n s p h]

theorem momCore_one (m : ℕ → ℝ) (n : ℕ) (s p : ℝ) (h : ∀ j < n, m j=0) :
    momCore m (n+1) s p = p^n * (((n:ℝ)+1)*s*m n + p*m (n+1)) := by
  rw [momCore, Finset.sum_range_succ, Finset.sum_range_succ, zero_prefix m n (n+1) s p h]
  simp [pow_succ]; ring

theorem momCore_two (m : ℕ → ℝ) (n : ℕ) (s p : ℝ) (h : ∀ j < n, m j=0) :
    momCore m (n+2) s p = p^n * (((n:ℝ)+1)*(n+2)/2*s^2*m n +
      ((n:ℝ)+2)*s*p*m (n+1) + p^2*m (n+2)) := by
  rw [momCore, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    zero_prefix m n (n+2) s p h]
  have hbin : ((n+2).choose n : ℝ) = ((n:ℝ)+1)*(n+2)/2 := by
    have e := Nat.choose_mul_factorial_mul_factorial (n := n+2) (k := n) (by omega)
    rw [show n + 2 - n = 2 by omega, Nat.factorial_succ, Nat.factorial_succ] at e
    have e' : (((n+2).choose n : ℕ):ℝ) * (n.factorial:ℝ) * 2 =
        ((n:ℝ)+2)*(((n:ℝ)+1)*(n.factorial:ℝ)) := by exact_mod_cast e
    apply mul_left_cancel₀ (show (n.factorial:ℝ) ≠ 0 by positivity)
    linear_combination e'/2
  rw [hbin, show (n+2).choose (n+1) = n+2 from Nat.choose_succ_self_right (n+1)]
  simp [show n+2-(n+1)=1 by omega, pow_succ]; ring

end JacobiLow
end

section
namespace OMA.S_mo_348570
open MeasureTheory Set Filter

theorem positive_shifted_diagonal (n : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    0 < ∫ z in (-1 : ℝ)..1, ((z+1)/2)^n * jacobiWeight α β z * jacobiValue n α β z := by
  rw [jacobi_moment_closed n n α β ha hb]
  simp only [Nat.choose_self, Nat.cast_one, one_mul]
  apply mul_pos (by positivity)
  apply ProbabilityTheory.beta_pos <;> linarith [Nat.cast_nonneg (α := ℝ) n]

theorem jacobiWeight_integrable (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    IntervalIntegrable (jacobiWeight α β) volume (-1) 1 := by
  apply intervalIntegral.intervalIntegrable_of_integral_ne_zero
  have h := positive_shifted_diagonal 0 α β ha hb
  simpa [jacobiValue, Ring.choose_zero_right] using h.ne'

theorem continuous_jacobiValue (n : ℕ) (α β : ℝ) : Continuous (jacobiValue n α β) := by
  unfold jacobiValue
  fun_prop

theorem signed_weight_integrable (n : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    IntervalIntegrable (fun z => jacobiWeight α β z * jacobiValue n α β z) volume (-1) 1 :=
  (jacobiWeight_integrable α β ha hb).mul_continuousOn (continuous_jacobiValue n α β).continuousOn

/-- Zero squared norm would force the signed Jacobi density to vanish a.e., contradicting
its strictly positive degree-n shifted moment. Endpoint values of real powers are irrelevant. -/
theorem jacobi_squared_norm_ne_zero (n : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    (∫ z in (-1 : ℝ)..1, jacobiWeight α β z * (jacobiValue n α β z)^2) ≠ 0 := by
  intro hz
  let w := jacobiWeight α β
  let p := jacobiValue n α β
  have hint : IntervalIntegrable (fun z => w z * (p z)^2) volume (-1) 1 :=
    (jacobiWeight_integrable α β ha hb).mul_continuousOn ((continuous_jacobiValue n α β).pow 2).continuousOn
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] (fun z => w z * (p z)^2) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with z h
    change 0 ≤ ((1-z)^α * (1+z)^β) * (p z)^2
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [h.2]) _) (Real.rpow_nonneg (by linarith [h.1]) _)) (sq_nonneg _)
  have he := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by norm_num) hnn hint).mp hz
  have he' : (fun z : ℝ => ((z+1)/2)^n * w z * p z) =ᵐ[volume.restrict (Ioc (-1:ℝ) 1)] 0 := by
    filter_upwards [he] with z h
    change w z * (p z)^2 = 0 at h
    rcases mul_eq_zero.mp h with hw | hp
    · simp [hw]
    · have hp' : p z = 0 := by simpa using hp
      simp [hp']
  have hm := (positive_shifted_diagonal n α β ha hb).ne'
  apply hm
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  calc
    _ = ∫ z in Ioc (-1:ℝ) 1, (0:ℝ) := integral_congr_ae he'
    _ = 0 := by simp

end OMA.S_mo_348570
end

section
namespace OMA.S_mo_348570

/-- The exact positive-input factorization in `main` implies a factorization of the
unnormalized kernel used for the power-series determinant. Neither factor needs to be smooth. -/
theorem unnormalize_separable (n : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β)
    (h : ∃ f g : ℝ → ℝ, ∀ x y : ℝ, 0 < x → 0 < y → jacobiCoefficient n α β x y = f x * g y) :
    ∃ f g : ℝ → ℝ, ∀ x y : ℝ, 0 < x → 0 < y →
      JacobiWeightedRays.K (fun z => jacobiWeight α β z * jacobiValue n α β z) x y = f x * g y := by
  let D := ∫ z in (-1:ℝ)..1, jacobiWeight α β z * (jacobiValue n α β z)^2
  have hd : D ≠ 0 := jacobi_squared_norm_ne_zero n α β ha hb
  obtain ⟨f,g,hfg⟩ := h
  refine ⟨fun x => D*f x, g, ?_⟩
  intro x y hx hy
  have he := hfg x y hx hy
  unfold jacobiCoefficient at he
  have hi := (div_eq_iff hd).mp he
  calc
    _ = ∫ z in (-1:ℝ)..1, Real.sinc (Real.sqrt (x^2+y^2-2*x*y*z)) *
        jacobiWeight α β z * jacobiValue n α β z := by
      unfold JacobiWeightedRays.K JacobiKernel.q
      apply intervalIntegral.integral_congr
      intro z _
      ring
    _ = _ := by rw [hi]; ring

end OMA.S_mo_348570
end

section
namespace OMA.S_mo_348570
open MeasureTheory ProbabilityTheory Real
noncomputable def signedWeight (n : ℕ) (α β z : ℝ) := jacobiWeight α β z * jacobiValue n α β z
noncomputable def rawMoment (n : ℕ) (α β : ℝ) (j : ℕ) := ∫ z : ℝ in (-1)..1, z^j * signedWeight n α β z

private theorem value_cont (n : ℕ) (α β : ℝ) : Continuous (jacobiValue n α β) := by
  unfold jacobiValue
  fun_prop

theorem weight_integrable (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    IntervalIntegrable (jacobiWeight α β) volume (-1) 1 := by
  have h := jacobi_moment_closed 0 0 α β ha hb
  simp [jacobiValue] at h
  by_contra hn
  rw [intervalIntegral.integral_undef hn] at h
  have hp := beta_pos (show 0 < β+1 by linarith) (show 0 < α+1 by linarith)
  exact (ne_of_gt (show 0 < 2 * (2^α * 2^β) * beta (β+1) (α+1) by positivity)) h.symm

theorem signed_integrable (n : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    IntervalIntegrable (signedWeight n α β) volume (-1) 1 :=
  (weight_integrable α β ha hb).mul_continuousOn (value_cont n α β).continuousOn

private noncomputable def D (n : ℕ) (α β : ℝ) (k : ℕ) :=
  (2:ℝ)^k * (2*(2^α*2^β)) * ((k.choose n:ℝ)*beta (β+k+1) (α+n+1))

private theorem plusMoment (n k : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    (∫ z : ℝ in (-1)..1, (z+1)^k * signedWeight n α β z) = D n α β k := by
  unfold D
  rw [mul_assoc, ← jacobi_moment_closed n k α β ha hb, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro z _
  simp only [signedWeight, div_pow]
  field_simp

private theorem expansion (n j : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β) :
    rawMoment n α β j = ∑ k ∈ Finset.range (j+1), ((-1:ℝ)^(j-k) * (j.choose k:ℝ)) * D n α β k := by
  let f := fun k (z:ℝ) => ((-1:ℝ)^(j-k) * (j.choose k:ℝ)) * ((z+1)^k * signedWeight n α β z)
  calc
    _ = ∫ z : ℝ in (-1)..1, ∑ k ∈ Finset.range (j+1), f k z := by
      apply intervalIntegral.integral_congr
      intro z _
      change z^j * signedWeight n α β z = _
      conv_lhs => lhs; lhs; rw [show z = (z+1)+(-1) by ring]
      rw [add_pow,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      dsimp [f]
      ring
    _ = _ := by
      have hi k : IntervalIntegrable (fun z : ℝ => (z+1)^k * signedWeight n α β z) volume (-1) 1 := by
        simpa only [mul_comm] using (signed_integrable n α β ha hb).mul_continuousOn (g := fun z : ℝ => (z+1)^k) (by fun_prop)
      rw [intervalIntegral.integral_finsetSum (f := f) (fun k _ => (hi k).const_mul _)]
      simp only [f,intervalIntegral.integral_const_mul,plusMoment n _ α β ha hb]

private theorem D_zero {n k : ℕ} (h : k<n) (α β : ℝ) : D n α β k = 0 := by simp [D,Nat.choose_eq_zero_of_lt h]

theorem rawMoment_zero {n j : ℕ} (h : j<n) (α β : ℝ) (ha : -1<α) (hb : -1<β) : rawMoment n α β j = 0 := by
  rw [expansion n j α β ha hb]
  apply Finset.sum_eq_zero
  intro k hk
  rw [D_zero (by have := Finset.mem_range.mp hk; omega), mul_zero]

private theorem tailSum (n d : ℕ) (α β : ℝ) (ha : -1<α) (hb : -1<β) :
    rawMoment n α β (n+d) = ∑ i ∈ Finset.range (d+1), ((-1:ℝ)^(d-i) * ((n+d).choose (n+i):ℝ)) * D n α β (n+i) := by
  rw [expansion n (n+d) α β ha hb, Nat.add_assoc, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (s := Finset.range n) (fun k hk => by rw [D_zero (Finset.mem_range.mp hk),mul_zero])]
  simp [Nat.add_sub_add_left]

private theorem diagonal (n : ℕ) (α β : ℝ) (ha : -1<α) (hb : -1<β) : rawMoment n α β n = D n α β n := by
  simpa using tailSum n 0 α β ha hb

theorem rawMoment_pos (n : ℕ) (α β : ℝ) (ha : -1<α) (hb : -1<β) : 0 < rawMoment n α β n := by
  rw [diagonal n α β ha hb]
  simp only [D,Nat.choose_self,Nat.cast_one,one_mul]
  have := beta_pos (show 0 < β+n+1 by linarith [Nat.cast_nonneg (α := ℝ) n]) (show 0 < α+n+1 by linarith [Nat.cast_nonneg (α := ℝ) n])
  positivity

private theorem beta_step {u v : ℝ} (hu : 0<u) (hv : 0<v) : beta (u+1) v = beta u v * u / (u+v) := by
  unfold beta
  rw [show u+1+v = (u+v)+1 by ring, Gamma_add_one hu.ne',Gamma_add_one (add_pos hu hv).ne']
  rw [div_mul_eq_mul_div, div_div]
  ring

private theorem choose2 (n : ℕ) : ((n+2).choose n:ℝ) = ((n:ℝ)+1)*(n+2)/2 := by
  rw [← Nat.choose_symm (show n≤n+2 by omega), show n+2-n=2 by omega, Nat.cast_choose_two]
  push_cast
  ring

private theorem D1 (n : ℕ) (α β : ℝ) (ha : -1<α) (hb : -1<β) :
    D n α β (n+1) = D n α β n * (2*((n:ℝ)+1)*(β+n+1)/((β+n+1)+(α+n+1))) := by
  have hu : 0<β+n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hv : 0<α+n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  simp only [D,Nat.choose_succ_self_right,Nat.choose_self,Nat.cast_one,one_mul,Nat.cast_add,
    pow_succ, ← add_assoc β (n:ℝ) 1, beta_step hu hv]
  ring

private theorem D2 (n : ℕ) (s : ℝ) (hs : -1<s) :
    D n s s (n+2) = D n s s n * (((n:ℝ)+1)*(n+2)*(s+n+2)/(2*(s+n+1)+1)) := by
  have hu : 0<s+n+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu' : 0<s+n+1+1 := by linarith
  simp only [D,choose2,Nat.choose_self,Nat.cast_one,one_mul,Nat.cast_add,Nat.cast_ofNat,
    pow_add, show s+((n:ℝ)+2)+1 = s+n+1+1+1 by ring, beta_step hu' hu, beta_step hu hu]
  have h₁ : s+(n:ℝ)+1+(s+n+1) ≠ 0 := by linarith
  have h₂ : s+(n:ℝ)+1+1+(s+n+1) ≠ 0 := by linarith
  have h₃ : 2*(s+(n:ℝ)+1)+1 ≠ 0 := by linarith
  field_simp [h₁,h₂,h₃]
  ring

theorem rawMoment_ratio_one (n : ℕ) (α β : ℝ) (ha : -1<α) (hb : -1<β) :
    rawMoment n α β (n+1) / rawMoment n α β n = ((n:ℝ)+1)*(β-α)/(2*n+α+β+2) := by
  have h := tailSum n 1 α β ha hb
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,pow_one,
    Nat.choose_succ_self_right,Nat.cast_succ,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_zero,
    one_mul,Nat.add_zero] at h
  rw [D1 n α β ha hb] at h
  have hd := (diagonal n α β ha hb).symm
  rw [hd] at h
  have hn := (rawMoment_pos n α β ha hb).ne'
  have h₁ : β+(n:ℝ)+1+(α+n+1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₂ : 2*(n:ℝ)+α+β+2 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  apply (div_eq_iff hn).2
  rw [h,show 2*(n:ℝ)+α+β+2 = β+n+1+(α+n+1) by ring]
  field_simp [h₁]
  ring

theorem rawMoment_ratio_two_symm (n : ℕ) (s : ℝ) (hs : -1<s) :
    rawMoment n s s (n+2) / rawMoment n s s n = (((n:ℝ)+1)*(n+2)/2)/(2*n+2*s+3) := by
  have h := tailSum n 2 s s hs hs
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.add_zero,Nat.sub_zero,
    Nat.reduceSubDiff,pow_one,Nat.sub_self,pow_zero,Nat.choose_self,Nat.cast_one,one_mul] at h
  have hc : ((n+2).choose (n+1):ℝ) = (n:ℝ)+2 := by rw [Nat.choose_succ_self_right]; push_cast; ring
  rw [choose2,hc,D1 n s s hs hs,D2 n s hs,← diagonal n s s hs hs] at h
  have hn := (rawMoment_pos n s s hs hs).ne'
  have h₁ : s+(n:ℝ)+1+(s+n+1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₂ : 2*(s+(n:ℝ)+1)+1 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hD : 2*((n:ℝ)+1)*(s+n+1)/(s+n+1+(s+n+1)) = n+1 := by
    apply (div_eq_iff h₁).2
    ring
  rw [hD] at h
  apply (div_eq_iff hn).2
  rw [h,show 2*(n:ℝ)+2*s+3 = 2*(s+n+1)+1 by ring]
  field_simp [h₁,h₂]
  ring

end OMA.S_mo_348570
end

section
namespace JacobiAssembly
open JacobiWeightedRays JacobiLow JacobiKernel MeasureTheory MvPolynomial

theorem parameters_of_separable {w : ℝ → ℝ} (hw : IntervalIntegrable w volume (-1) 1)
    (n : ℕ) (α β : ℝ) (ha : -1 < α) (hb : -1 < β)
    (h0 : ∀ j < n, moment w j = 0) (hn : moment w n ≠ 0)
    (mean : moment w (n+1) / moment w n = ((n:ℝ)+1)*((β-α)/(2*n+α+β+2)))
    (second : α=β → moment w (n+2) / moment w n = (((n:ℝ)+1)*(n+2)/2)/(2*n+2*α+3))
    (sep : ∃ f g : ℝ → ℝ, ∀ x y, 0<x → 0<y → K w x y = f x * g y) : α=0 ∧ β=0 := by
  let m := moment w
  let u := m (n+1) / m n
  let v := m (n+2) / m n
  let l := (n:ℝ)+1
  let A := fun (x y : ℝ) (k : ℕ) => c k * momCore m k (x^2+y^2) (-2*x*y)
  let D := fun x y : ℝ => (-2*x*y)^n * m n
  let H : ℝ → ℝ → ℕ → ℝ := fun x y i => match i with
    | 0 => c n
    | 1 => c (n+1) * (l*(x^2+y^2)-2*u*x*y)
    | 2 => c (n+2) * (l*(l+1)/2*(x^2+y^2)^2 + (l+1)*(x^2+y^2)*(-2*x*y)*u + 4*v*(x*y)^2)
    | i+3 => A x y (n+(i+3)) / D x y
  have hn' : m n ≠ 0 := hn
  have du : m n * u = m (n+1) := by dsimp [u]; field_simp
  have dv : m n * v = m (n+2) := by dsimp [v]; field_simp
  have factor (x y : ℝ) (hx : x ≠ 0) (hy : y ≠ 0) (i : ℕ) :
      A x y (n+i) = D x y * H x y i := by
    have hd : D x y ≠ 0 := mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (by norm_num) hx) hy)) hn'
    match i with
    | 0 => simp [A, H, D, momCore_at m n _ _ h0, mul_comm]
    | 1 => simp only [A, H, D, momCore_one m n _ _ h0]; rw [← du]; ring
    | 2 => simp only [A, H, D, momCore_two m n _ _ h0, l]; rw [← du, ← dv]; ring
    | i+3 => simp [H, hd, mul_div_cancel₀, mul_comm]
  let grid : Bool → ℝ := fun b => if b then 2 else 1
  let point : Sum Bool Bool → ℝ := Sum.elim grid grid
  have ev (i j : Bool) (k : ℕ) : eval point (JacobiRays.atPair (P w) i j k) = A (grid i) (grid j) k := by
    rw [JacobiRays.atPair, eval_rename, eval_P_moments]
    simp [A, momCore, m, JacobiRays.coord, point]
  have raw (k : ℕ) : conv (A 1 1) (A 2 2) k = conv (A 1 2) (A 2 1) k := by
    have h := congrArg (eval point) (determinant hw sep k)
    simp only [map_sum, map_mul, ev, grid, Bool.false_eq_true, ↓reduceIte] at h
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A 1 1 i * A 2 2 j) k,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => A 1 2 i * A 2 1 j) k] at h
    exact h
  have pref (x y : ℝ) (k : ℕ) (hk : k<n) : A x y k = 0 := by
    simp [A, momCore_lt m n k _ _ h0 hk]
  have normConv (x y z t : ℝ) (hx : x≠0) (hy : y≠0) (hz : z≠0) (ht : t≠0) (j : ℕ) :
      conv (A x y) (A z t) (2*n+j) = (D x y * D z t) * conv (H x y) (H z t) j := by
    rw [shifted_conv _ _ n j (pref x y) (pref z t)]
    simp only [conv, factor x y hx hy, factor z t hz ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have cross (j : ℕ) : conv (H 1 1) (H 2 2) j = conv (H 1 2) (H 2 1) j := by
    have h := raw (2*n+j)
    rw [normConv 1 1 2 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num),
      normConv 1 2 2 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)] at h
    have eqD : D 1 1 * D 2 2 = D 1 2 * D 2 1 := by
      simp only [D, mul_mul_mul_comm _ (m n), ← mul_pow]; norm_num
    rw [← eqD] at h
    exact mul_left_cancel₀ (by dsimp [D]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hn') (mul_ne_zero (pow_ne_zero _ (by norm_num)) hn')) h
  obtain ⟨hu,he⟩ := two_grid_minors H (c n) (c (n+1)) (c (n+2)) l u v
    (JacobiMinors.c_ne _) (JacobiMinors.c_ne _) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun h x y => by simp [H,h]) cross
  apply JacobiMinors.parameters_of_minors n α β u v ha hb mean second
  · simp [hu]
  · dsimp [l] at he
    change c n * c (n+2) * _ = c (n+1)^2 * _
    linear_combination he

end JacobiAssembly
end

section
open OMA.S_mo_348570 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348570.main) := by
  rintro ⟨α, β, n, ha, hb, hnon, sep⟩
  have hm (j : ℕ) : JacobiWeightedRays.moment (signedWeight n α β) j = rawMoment n α β j := by
    unfold JacobiWeightedRays.moment rawMoment
    apply intervalIntegral.integral_congr
    intro z _
    apply mul_comm
  obtain ⟨hzα, hzβ⟩ := JacobiAssembly.parameters_of_separable
    (signed_integrable n α β ha hb) n α β ha hb
    (fun j hj => (hm j).trans (rawMoment_zero hj α β ha hb))
    (by rw [hm]; exact (rawMoment_pos n α β ha hb).ne')
    (by rw [hm, hm, ← mul_div_assoc]; exact rawMoment_ratio_one n α β ha hb)
    (by intro e; subst β; rw [hm, hm]; exact rawMoment_ratio_two_symm n α ha)
    (unnormalize_separable n α β ha hb sep)
  exact hnon.elim (fun h => h hzα) (fun h => h hzβ)
end
