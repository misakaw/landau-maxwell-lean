module
public import Sharp.ShiftKernel28
public import Sharp.ShiftPower28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom

private theorem poly_exp_absorb {s V : ℝ} (hs : 0 ≤ s) (hV : 0 ≤ V) :
    (1 + s + V)^3 * Real.exp (-s/4) ≤ 39304 * (1 + V^3) := by
  have he : 1 + s ≤ 17 * Real.exp (s/16) := by
    have hx := Real.add_one_le_exp (s/16)
    have hmul : s ≤ 16 * Real.exp (s/16) := by nlinarith [hx]
    nlinarith [hx]
  have hv : (1 + V)^3 ≤ 8 * (1 + V^3) := by
    by_cases h : V ≤ 1
    · have h1 : 1 + V ≤ 2 := by linarith
      nlinarith [sq_nonneg V]
    · have h1 : 1 + V ≤ 2 * V := by linarith
      have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + V) h1 3
      nlinarith [sq_nonneg V]
  have hfactor : 1 + s + V ≤ (1+s)*(1+V) := by nlinarith
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 1+s+V) hfactor 3
  have hs3 : (1+s)^3 ≤ (17 * Real.exp (s/16))^3 :=
    pow_le_pow_left₀ (by positivity) he 3
  have hprod : (1+s)^3*(1+V)^3 ≤ (17*Real.exp (s/16))^3*(8*(1+V^3)) :=
    mul_le_mul hs3 hv (by positivity) (by positivity)
  have hexp3 : Real.exp (s/16)^3 = Real.exp (3*s/16) := by
    calc
      Real.exp (s/16)^3 = Real.exp (s/16) * Real.exp (s/16) * Real.exp (s/16) := by ring
      _ = Real.exp (s/16 + s/16 + s/16) := by rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (3*s/16) := by congr 1; ring
  have hexp : Real.exp (-s/4) * Real.exp (3*s/16) = Real.exp (-s/16) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdecay : Real.exp (-s/16) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hs])
  calc
    (1+s+V)^3 * Real.exp (-s/4)
      ≤ ((1+s)*(1+V))^3 * Real.exp (-s/4) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
    _ = (1+s)^3*(1+V)^3*Real.exp (-s/4) := by rw [mul_pow]
    _ ≤ (17*Real.exp (s/16))^3*(8*(1+V^3))*Real.exp (-s/4) :=
        mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg _)
    _ = 39304*(1+V^3)*Real.exp (-s/16) := by
      rw [mul_pow, hexp3]
      calc
        17^3 * Real.exp (3*s/16) * (8*(1+V^3)) * Real.exp (-s/4)
            = 39304*(1+V^3)*(Real.exp (3*s/16)*Real.exp (-s/4)) := by ring
        _ = 39304*(1+V^3)*Real.exp (-s/16) := by rw [mul_comm (Real.exp (3*s/16)), hexp]
    _ ≤ 39304*(1+V^3) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hdecay
        (by positivity : 0 ≤ (39304:ℝ)*(1+V^3))
private theorem gauss_scaled_compare {d : ℕ} {q : ℝ} (hq : 0 < q) (u : Space d) :
    gauss (q^2) u ≤ (2:ℝ)^d * Real.exp (-r2 (q⁻¹ • u)/4) * gauss (2*q^2) u := by
  let A : ℝ := Real.sqrt (Real.pi * (2*q^2))
  let B : ℝ := Real.sqrt (Real.pi * (2*(2*q^2)))
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hBbound : B ≤ 2*A := by
    dsimp [A,B]
    have hs := Real.sqrt_mul (show 0 ≤ 2 by norm_num) (Real.pi*(2*q^2))
    have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
    rw [show Real.pi*(2*(2*q^2)) = 2*(Real.pi*(2*q^2)) by ring, hs]
    nlinarith [hs2, Real.sqrt_nonneg (Real.pi*(2*q^2))]
  have hcoef : A⁻¹ ≤ 2*B⁻¹ := by
    have hh : 1/A ≤ 2/B := (div_le_div_iff₀ hA hB).2 (by nlinarith [hBbound])
    simpa [div_eq_mul_inv] using hh
  have hcoefPow : A⁻¹^d ≤ (2*B⁻¹)^d :=
    pow_le_pow_left₀ (by positivity) hcoef d
  have hnorm : r2 (q⁻¹ • u) = (q⁻¹)^2 * r2 u := by rw [r2_smul]
  have hexp : -r2 u/(2*q^2) = -r2 u/(4*q^2) + -r2 (q⁻¹ • u)/4 := by
    rw [hnorm]
    field_simp
    ring
  unfold gauss
  rw [hexp, Real.exp_add]
  have hcoefPow' : A⁻¹^d ≤ 2^d * B⁻¹^d := by
    calc
      A⁻¹^d ≤ (2*B⁻¹)^d := hcoefPow
      _ = 2^d * B⁻¹^d := by rw [mul_pow]
  calc
    A⁻¹^d * (Real.exp (-r2 u/(4*q^2)) * Real.exp (-r2 (q⁻¹ • u)/4))
        ≤ 2^d * B⁻¹^d * (Real.exp (-r2 u/(4*q^2)) * Real.exp (-r2 (q⁻¹ • u)/4)) :=
          mul_le_mul_of_nonneg_right hcoefPow' (mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))
    _ = 2^d * Real.exp (-r2 (q⁻¹ • u)/4) *
        (B⁻¹^d * Real.exp (-r2 u/(4*q^2))) := by ring
    _ = 2^d * Real.exp (-r2 (q⁻¹ • u)/4) *
        ((Real.sqrt (Real.pi * (2*(2*q^2))))⁻¹^d * Real.exp (-r2 u/(2*(2*q^2)))) := by
      congr 2; simp only [show 2*(2*q^2)=4*q^2 by ring]
/-- The shifted kernel times the sixth size power is bounded by a wider
Gaussian, uniformly in q, y, and v up to the stated cubic velocity factor. -/
theorem weight_size_six_le_wide_gauss {d : ℕ} {q : ℝ} (hq : 0 < q)
    (y v x : Space d) :
    weightK q (q⁻¹ • (x-y)) * size (q⁻¹ • (x-y)) v ^ 6 ≤
      (39304*(2:ℝ)^d) * (1+(r2 v)^3) * gauss (2*q^2) (x-y) := by
  let n : Space d := q⁻¹ • (x-y)
  have hqn : q • n = x-y := by
    dsimp [n]
    rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  have hsix : size n v ^ 6 = (1+r2 n+r2 v)^3 := size_six n v
  have hkernel := gauss_scaled_compare hq (x-y)
  have habsorb := poly_exp_absorb (r2_nonneg n) (r2_nonneg v)
  calc
    weightK q n * size n v ^ 6 = gauss (q^2) (x-y) * (1+r2 n+r2 v)^3 := by
      rw [weightK, hqn, hsix]
    _ ≤ (2:ℝ)^d * Real.exp (-r2 n/4) * gauss (2*q^2) (x-y) *
        (1+r2 n+r2 v)^3 := by
      exact mul_le_mul_of_nonneg_right hkernel (pow_nonneg (by linarith [r2_nonneg n, r2_nonneg v]) 3)
    _ = (2:ℝ)^d * gauss (2*q^2) (x-y) *
        ((1+r2 n+r2 v)^3 * Real.exp (-r2 n/4)) := by ring
    _ ≤ (2:ℝ)^d * gauss (2*q^2) (x-y) * (39304*(1+(r2 v)^3)) := by
      exact mul_le_mul_of_nonneg_left habsorb (mul_nonneg (by positivity) (gauss_pos _ (by positivity)).le)
    _ = (39304*(2:ℝ)^d) * (1+(r2 v)^3) * gauss (2*q^2) (x-y) := by ring
/-- Uniform in q and y: the sixth-size kernel has finite integral bounded
by a dimension-only constant times one plus the velocity sixth moment. -/
theorem weight_size_six_integral_bound {d : ℕ} (q : ℝ) (hq : 0 < q)
    (y v : Space d) :
    Integrable (fun x : Space d => weightK q (q⁻¹ • (x-y)) *
      size (q⁻¹ • (x-y)) v ^ 6) ∧
    (∫ x : Space d, weightK q (q⁻¹ • (x-y)) * size (q⁻¹ • (x-y)) v ^ 6) ≤
      (39304*(2:ℝ)^d) * (1+(r2 v)^3) := by
  let f : Space d → ℝ := fun x => weightK q (q⁻¹ • (x-y)) * size (q⁻¹ • (x-y)) v ^ 6
  let K : ℝ := (39304*(2:ℝ)^d) * (1+(r2 v)^3)
  have hq2 : 0 < 2*q^2 := by positivity
  have hg : Integrable (fun x : Space d => gauss (2*q^2) (x-y)) := by
    have hbase := integrable_gauss d hq2
    exact (measurePreserving_sub_right volume y).integrable_comp_of_integrable hbase
  have hdom : Integrable (fun x : Space d => K * gauss (2*q^2) (x-y)) :=
    hg.const_mul K
  have hfmeas : AEStronglyMeasurable f volume := by
    have hc : Continuous f := by
      dsimp [f,weightK,size]
      fun_prop
    exact hc.aestronglyMeasurable
  have hfnorm : ∀ x, ‖f x‖ ≤ K * gauss (2*q^2) (x-y) := by
    intro x
    have hpoint := weight_size_six_le_wide_gauss hq y v x
    have hnonneg : 0 ≤ f x := by
      dsimp [f]
      exact mul_nonneg (gauss_pos _ (by positivity)).le (pow_nonneg (Real.sqrt_nonneg _) 6)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    simpa [K] using hpoint
  have hi : Integrable f := hdom.mono' hfmeas (ae_of_all _ hfnorm)
  have hpoint (x : Space d) : f x ≤ K * gauss (2*q^2) (x-y) := by
    have := weight_size_six_le_wide_gauss hq y v x
    simpa [f,K] using this
  have hint : (∫ x : Space d, gauss (2*q^2) (x-y)) = 1 := by
    have hfun : (fun x : Space d => gauss (2*q^2) (x-y)) =
        (fun x => gauss (2*q^2) (x + -y)) := by funext x; rw [sub_eq_add_neg]
    rw [hfun, integral_add_right_eq_self (fun x : Space d => gauss (2*q^2) x) (-y)]
    exact integral_gauss d hq2
  refine ⟨hi,?_⟩
  calc
    (∫ x, f x) ≤ ∫ x, K * gauss (2*q^2) (x-y) :=
      integral_mono hi hdom (fun x => hpoint x)
    _ = K := by rw [integral_const_mul, hint, mul_one]
    _ = (39304*(2:ℝ)^d) * (1+(r2 v)^3) := rfl
private theorem r2_shift_lower {d : ℕ} (n v : Space d) (z b : ℝ)
    (hb : r2 v ≤ b) (hz : |z| ≤ 1) :
    r2 n / 2 - b ≤ r2 (n-z • v) := by
  have hzsq : z^2 ≤ 1 := by
    have hz' := abs_le.mp hz
    nlinarith [sq_nonneg (1-z), sq_nonneg (1+z)]
  have hzv : z^2 * r2 v ≤ b := by
    calc
      z^2*r2 v ≤ 1*r2 v := mul_le_mul_of_nonneg_right hzsq (r2_nonneg v)
      _ ≤ b := by simpa using hb
  have hcoord (i : Fin d) : n i ^ 2 ≤
      2*(n i-z*v i)^2 + 2*(z*v i)^2 := by
    nlinarith [sq_nonneg ((n i-z*v i)-z*v i)]
  have hsa : (∑ i, (n i-z*v i)^2) = r2 (n-z • v) := by simp [r2, Pi.sub_apply, Pi.smul_apply]
  have hsb : (∑ i, (z*v i)^2) = z^2*r2 v := by
    calc
      (∑ i, (z*v i)^2) = r2 (z • v) := by simp [r2, Pi.smul_apply]
      _ = z^2*r2 v := r2_smul v z
  have hsum : r2 n ≤ 2*r2 (n-z • v) + 2*z^2*r2 v := by
    calc
      r2 n = ∑ i, n i^2 := rfl
      _ ≤ ∑ i, (2*(n i-z*v i)^2 + 2*(z*v i)^2) := Finset.sum_le_sum fun i _ => hcoord i
      _ = 2*r2 (n-z • v) + 2*z^2*r2 v := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsa, hsb]
        ring
  linarith

private theorem gauss_two_shift_bound {d : ℕ} {q b : ℝ} (hq : 0 < q)
    {n v : Space d} {z : ℝ} (hb : r2 v ≤ b) (hz : |z| ≤ 1) :
    gauss (2*q^2) (q • (n-z • v)) ≤
      (2:ℝ)^d * Real.exp (b/4) * gauss (4*q^2) (q • n) := by
  let A : ℝ := Real.sqrt (Real.pi*(2*(2*q^2)))
  let B : ℝ := Real.sqrt (Real.pi*(2*(4*q^2)))
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hBbound : B ≤ 2*A := by
    dsimp [A,B]
    have hs := Real.sqrt_mul (show 0 ≤ 2 by norm_num) (Real.pi*(2*(2*q^2)))
    have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
    rw [show Real.pi*(2*(4*q^2)) = 2*(Real.pi*(2*(2*q^2))) by ring,hs]
    nlinarith [hs2, Real.sqrt_nonneg (Real.pi*(2*(2*q^2)))]
  have hcoef : A⁻¹^d ≤ 2^d*B⁻¹^d := by
    have hbase : A⁻¹ ≤ 2*B⁻¹ := by
      have hh : 1/A ≤ 2/B := (div_le_div_iff₀ hA hB).2 (by nlinarith [hBbound])
      simpa [div_eq_mul_inv] using hh
    calc
      A⁻¹^d ≤ (2*B⁻¹)^d := pow_le_pow_left₀ (by positivity) hbase d
      _ = 2^d*B⁻¹^d := by rw [mul_pow]
  have hnorm : r2 (q • (n-z • v)) = q^2*r2 (n-z • v) := by rw [r2_smul]
  have hnorm2 : r2 (q • n) = q^2*r2 n := by rw [r2_smul]
  have hexp : -r2 (q • (n-z • v))/(2*(2*q^2)) ≤
      b/4-r2 (q • n)/(2*(4*q^2)) := by
    rw [hnorm, hnorm2]
    have hlower := r2_shift_lower n v z b hb hz
    have hqpos : 0 < q^2 := sq_pos_of_pos hq
    field_simp
    nlinarith [hlower]
  unfold gauss
  calc
    A⁻¹^d * Real.exp (-r2 (q • (n-z • v))/(2*(2*q^2)))
      ≤ A⁻¹^d * Real.exp (b/4-r2 (q • n)/(2*(4*q^2))) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    _ ≤ 2^d*B⁻¹^d*Real.exp (b/4-r2 (q • n)/(2*(4*q^2))) :=
        mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
    _ = (2:ℝ)^d*Real.exp (b/4)*
        (B⁻¹^d*Real.exp (-r2 (q • n)/(2*(4*q^2)))) := by
      rw [show b/4-r2 (q • n)/(2*(4*q^2)) = b/4 + -(r2 (q • n)/(2*(4*q^2))) by ring, Real.exp_add]
      ring
/-- Uniform kernel tail for bounded velocity and |z|≤1. The constant is
independent of q, n, v, and z; it depends only on d and b. -/
theorem bounded_shift_kernel_tail {d : ℕ} (q b : ℝ) (hq : 0 < q) (hb : 0 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n v : Space d) (z : ℝ), r2 v ≤ b → |z| ≤ 1 →
      weightK q (move n v z) * size (move n v z) v ^ 6 ≤
        C * gauss (4*q^2) (q • n) := by
  let C : ℝ := (39304*(2:ℝ)^d)*(1+b^3)*(2:ℝ)^d*Real.exp (b/4)
  have hC : 1 ≤ C := by
    dsimp [C]
    have hpow1 : 1 ≤ (2:ℝ)^d := one_le_pow₀ (by norm_num)
    have hb3 : 1 ≤ 1+b^3 := by linarith [pow_nonneg hb 3]
    have he : 1 ≤ Real.exp (b/4) := by
      have hh := Real.add_one_le_exp (b/4)
      linarith [hb]
    have hfirst : 1 ≤ 39304*(2:ℝ)^d := by
      calc
        1 = 1*1 := by ring
        _ ≤ 39304*(2:ℝ)^d := mul_le_mul (by norm_num) hpow1 (by norm_num) (by norm_num)
    calc
      1 = 1*1*1*1 := by ring
      _ ≤ 39304*(2:ℝ)^d*(1+b^3)*(2:ℝ)^d*Real.exp (b/4) := by
        gcongr
  refine ⟨C,hC,?_⟩
  intro n v z hv hz
  let x : Space d := q • n
  let y : Space d := q • (z • v)
  have hcenter : x-y = q • move n v z := by
    dsimp [x,y,move]
    rw [smul_sub]
  have harg : q⁻¹ • (x-y) = move n v z := by
    rw [hcenter, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
  have hwide := weight_size_six_le_wide_gauss hq y v x
  rw [harg] at hwide
  have hgauss := gauss_two_shift_bound (n := n) (v := v) (z := z) hq hv hz
  have hgauss' : gauss (2*q^2) (x-y) ≤
      (2:ℝ)^d*Real.exp (b/4)*gauss (4*q^2) (q • n) := by
    rw [hcenter]
    simpa [move] using hgauss
  have hvel : 1+(r2 v)^3 ≤ 1+b^3 := by
    simpa [add_comm] using add_le_add_left (pow_le_pow_left₀ (r2_nonneg v) hv 3) 1
  have hgauss0 : 0 ≤ gauss (2*q^2) (x-y) := (gauss_pos _ (by positivity)).le
  have hcoef0 : 0 ≤ 39304*(2:ℝ)^d := by positivity
  have hproduct : (1+(r2 v)^3)*gauss (2*q^2) (x-y) ≤
      (1+b^3)*((2:ℝ)^d*Real.exp (b/4)*gauss (4*q^2) (q • n)) := by
    calc
      (1+(r2 v)^3)*gauss (2*q^2) (x-y) ≤ (1+b^3)*gauss (2*q^2) (x-y) :=
        mul_le_mul_of_nonneg_right hvel hgauss0
      _ ≤ (1+b^3)*((2:ℝ)^d*Real.exp (b/4)*gauss (4*q^2) (q • n)) :=
        mul_le_mul_of_nonneg_left hgauss' (by positivity)
  calc
    weightK q (move n v z) * size (move n v z) v ^ 6
      ≤ (39304*(2:ℝ)^d)*(1+(r2 v)^3)*gauss (2*q^2) (x-y) := by
        simpa [x,y] using hwide
    _ ≤ (39304*(2:ℝ)^d)*(1+b^3)*((2:ℝ)^d*Real.exp (b/4)*gauss (4*q^2) (q • n)) :=
      by simpa [mul_assoc] using mul_le_mul_of_nonneg_left hproduct hcoef0
    _ = C*gauss (4*q^2) (q • n) := by dsimp [C]; ring
end Shift
end
end Landau.Sharp
