module
public import Sharp.HighLaw28Fourier
public import Sharp.Poly28Operator
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Filter Set
open scoped FourierTransform ComplexInnerProductSpace ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace GradDense28

variable {d : ℕ}
abbrev E := EuclideanSpace ℝ (Fin d)

open Landau.Sharp.Dual

theorem pow_le_exp_mul (r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    r ^ m ≤ Real.exp ((m : ℝ) * r) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      r ^ (m + 1) = r ^ m * r := by rw [pow_succ]
      _ ≤ Real.exp ((m : ℝ) * r) * Real.exp r := by
        apply mul_le_mul ih ((le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)).trans
          (Real.add_one_le_exp r)) hr (by positivity)
      _ = Real.exp ((m + 1 : ℕ) * r) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring

theorem phase_abs_le (k x : Space d) :
    |HighLaw28.phase k x| ≤ (∑ i, |k i|) * ‖x‖ := by
  calc
    |HighLaw28.phase k x| = |∑ i, k i * x i| := rfl
    _ ≤ ∑ i, |k i * x i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i, |k i| * |x i| := by simp_rw [abs_mul]
    _ ≤ ∑ i, |k i| * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      have hcoord : |x i| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i)
      exact mul_le_mul_of_nonneg_left hcoord (abs_nonneg _)
    _ = (∑ i, |k i|) * ‖x‖ := by rw [Finset.sum_mul]

theorem phase_poly (k : Space d) : Poly 1 (HighLaw28.phase k) := by
  classical
  change Poly 1 (fun v => ∑ i, k i * v i)
  exact Poly.sum (F := fun i x => k i * x i) Finset.univ
    (fun i _ => (Poly.variable i).smul (k i))

theorem D_phase_pow_succ (k : Space d) (m : ℕ) (i : Fin d) (x : Space d) :
    D i (fun y => HighLaw28.phase k y ^ (m + 1)) x =
      ((m + 1 : ℕ) : ℝ) * k i * HighLaw28.phase k x ^ m := by
  induction m with
  | zero =>
    simpa using (HighLaw28.D_phase k i x)
  | succ m ih =>
    have hsmooth : ContDiff ℝ ∞ (fun y => HighLaw28.phase k y ^ (m + 1)) :=
      (HighLaw28.phase_smooth k).pow _
    calc
      D i (fun y => HighLaw28.phase k y ^ (m + 1 + 1)) x =
          D i (fun y => HighLaw28.phase k y ^ (m + 1) * HighLaw28.phase k y) x := by
        congr 1
      _ = D i (fun y => HighLaw28.phase k y ^ (m + 1)) x * HighLaw28.phase k x +
          HighLaw28.phase k x ^ (m + 1) * D i (HighLaw28.phase k) x :=
        D_mul i x hsmooth (HighLaw28.phase_smooth k)
      _ = ((m + 1 : ℕ) : ℝ) * k i * HighLaw28.phase k x ^ m * HighLaw28.phase k x +
          HighLaw28.phase k x ^ (m + 1) * k i := by rw [ih, HighLaw28.D_phase]
      _ = ((m + 1 + 1 : ℕ) : ℝ) * k i * (HighLaw28.phase k x ^ m * HighLaw28.phase k x) := by
        rw [pow_succ]
        push_cast
        ring

theorem exp_memLp_two (μ : Measure (Space d))
    (hExp : ∀ a : ℝ, Integrable (fun x : Space d => Real.exp (a * ‖x‖)) μ)
    (a : ℝ) : MemLp (fun x : Space d => Real.exp (a * ‖x‖)) 2 μ := by
  have hsquare : Integrable (fun x : Space d => (Real.exp (a * ‖x‖)) ^ 2) μ := by
    have heq : (fun x : Space d => (Real.exp (a * ‖x‖)) ^ 2) =
        fun x => Real.exp ((2 * a) * ‖x‖) := by
      funext x
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact hExp (2 * a)
  exact (memLp_two_iff_integrable_sq (by fun_prop)).2 hsquare

theorem phase_pow_memLp_two (μ : Measure (Space d)) (k : Space d) (m : ℕ)
    (hExp : ∀ a : ℝ, Integrable (fun x : Space d => Real.exp (a * ‖x‖)) μ) :
    MemLp (fun x => HighLaw28.phase k x ^ m) 2 μ := by
  let K : ℝ := ∑ i, |k i|
  let a : ℝ := (m : ℝ) * K
  have hInt : Integrable (fun x : Space d => Real.exp ((2 * a) * ‖x‖)) μ := hExp (2 * a)
  have hphaseCont := (HighLaw28.phase_smooth k).continuous
  have hphasePowCont : Continuous (fun x : Space d => HighLaw28.phase k x ^ m) :=
    (continuous_pow m).comp hphaseCont
  have hsq : Integrable (fun x : Space d => (HighLaw28.phase k x ^ m) ^ 2) μ := by
    apply hInt.mono' ((continuous_pow 2).comp hphasePowCont).aestronglyMeasurable
    filter_upwards [] with x
    have hp := pow_le_exp_mul |HighLaw28.phase k x| (abs_nonneg _) (2 * m)
    have hphase := phase_abs_le k x
    have hnonnegK : 0 ≤ K := Finset.sum_nonneg fun i _ => abs_nonneg (k i)
    have hnonnegx : 0 ≤ ‖x‖ := norm_nonneg _
    have hsqpow : (HighLaw28.phase k x ^ m) ^ 2 =
        |HighLaw28.phase k x| ^ (2 * m) := by
      calc
        (HighLaw28.phase k x ^ m) ^ 2 =
            |HighLaw28.phase k x ^ m| ^ 2 := (sq_abs _).symm
        _ = |HighLaw28.phase k x| ^ (m * 2) := by rw [abs_pow, ← pow_mul]
        _ = |HighLaw28.phase k x| ^ (2 * m) := by rw [Nat.mul_comm]
    have he : Real.exp (((2 * m : ℕ) : ℝ) * |HighLaw28.phase k x|) ≤
        Real.exp ((2 * a) * ‖x‖) := by
      apply Real.exp_le_exp.mpr
      have hphaseK : |HighLaw28.phase k x| ≤ K * ‖x‖ := by simpa [K] using hphase
      have hm : 0 ≤ 2 * (m : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hphaseK hm
      calc
        ((2 * m : ℕ) : ℝ) * |HighLaw28.phase k x| =
            (2 * (m : ℝ)) * |HighLaw28.phase k x| := by norm_num
        _ ≤ (2 * (m : ℝ)) * (K * ‖x‖) := hmul
        _ = (2 * a) * ‖x‖ := by dsimp [a]; ring
    calc
      ‖(HighLaw28.phase k x ^ m) ^ 2‖ = (HighLaw28.phase k x ^ m) ^ 2 := by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      _ = |HighLaw28.phase k x| ^ (2 * m) := hsqpow
      _ ≤ Real.exp (((2 * m : ℕ) : ℝ) * |HighLaw28.phase k x|) := hp
      _ ≤ Real.exp ((2 * a) * ‖x‖) := he
  exact (memLp_two_iff_integrable_sq (by fun_prop)).2 hsq

theorem phaseMoment_integrable (μ : Measure (Space d)) (H : Space d → Space d)
    (k : Space d) (m : ℕ)
    (hH : ∀ i : Fin d, MemLp (fun x => H x i) 2 μ)
    (hExp : ∀ a : ℝ, Integrable (fun x : Space d => Real.exp (a * ‖x‖)) μ) :
    ∀ i : Fin d, Integrable (fun x => H x i * HighLaw28.phase k x ^ m) μ := by
  intro i
  exact (hH i).integrable_mul (phase_pow_memLp_two μ k m hExp)

theorem exp_weight_phaseMoment_integrable (μ : Measure (Space d))
    (H : Space d → Space d) (k : Space d) (m : ℕ)
    (hHmeas : ∀ i : Fin d, AEStronglyMeasurable (fun x => H x i) μ)
    (hWeight : ∀ i : Fin d, ∀ a : ℝ,
      Integrable (fun x => |H x i| * Real.exp (a * ‖x‖)) μ) :
    ∀ i : Fin d, Integrable (fun x => H x i * HighLaw28.phase k x ^ m) μ := by
  intro i
  let K : ℝ := ∑ j, |k j|
  let a : ℝ := (m : ℝ) * K
  have hphaseCont := (HighLaw28.phase_smooth k).continuous
  have hphasePowMeas : AEStronglyMeasurable
      (fun x => HighLaw28.phase k x ^ m) μ :=
    ((continuous_pow m).comp hphaseCont).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂μ,
      ‖H x i * HighLaw28.phase k x ^ m‖ ≤ |H x i| * Real.exp (a * ‖x‖) := by
    filter_upwards [] with x
    have hp := pow_le_exp_mul |HighLaw28.phase k x| (abs_nonneg _) m
    have hphase := phase_abs_le k x
    have hphaseK : |HighLaw28.phase k x| ≤ K * ‖x‖ := by simpa [K] using hphase
    have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hphaseK hm
    calc
      ‖H x i * HighLaw28.phase k x ^ m‖ =
          |H x i| * |HighLaw28.phase k x| ^ m := by simp [norm_mul]
      _ ≤ |H x i| * Real.exp ((m : ℝ) * |HighLaw28.phase k x|) :=
        mul_le_mul_of_nonneg_left hp (abs_nonneg _)
      _ ≤ |H x i| * Real.exp (a * ‖x‖) := by
        apply mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (calc
            (m : ℝ) * |HighLaw28.phase k x| ≤ (m : ℝ) * (K * ‖x‖) := hmul
            _ = a * ‖x‖ := by dsimp [a]; ring)) (abs_nonneg _)
  exact (hWeight i a).mono' ((hHmeas i).mul hphasePowMeas) hbound

def pairing (H : Space d → Space d) (k x : Space d) : ℝ :=
  ∑ i, H x i * k i

theorem pairing_phaseMoment_integrable (μ : Measure (Space d)) (H : Space d → Space d)
    (k : Space d)
    (m : ℕ) (hH : ∀ i : Fin d, MemLp (fun x => H x i) 2 μ)
    (hExp : ∀ a : ℝ, Integrable (fun x : Space d => Real.exp (a * ‖x‖)) μ) :
    Integrable (fun x => pairing H k x * HighLaw28.phase k x ^ m) μ := by
  have hsum : Integrable (fun x => ∑ i, (H x i * HighLaw28.phase k x ^ m) * k i) μ :=
    integrable_finsetSum Finset.univ fun i hi =>
    (phaseMoment_integrable μ H k m hH hExp i).mul_const (k i)
  convert hsum using 1
  funext x
  dsimp [pairing]
  symm
  calc
    (∑ i, (H x i * HighLaw28.phase k x ^ m) * k i) =
        ∑ i, (H x i * k i) * HighLaw28.phase k x ^ m := by
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (∑ i, H x i * k i) * HighLaw28.phase k x ^ m := by rw [Finset.sum_mul]

theorem pairing_phaseMoment_zero (μ : Measure (Space d)) (H : Space d → Space d)
    (k : Space d)
    (m : ℕ)
    (hPoly : ∀ (n : ℕ) (f : Space d → ℝ), Poly n f →
      ∫ x, ∑ i, H x i * D i f x ∂μ = 0) :
    ∫ x, pairing H k x * HighLaw28.phase k x ^ m ∂μ = 0 := by
  let f : Space d → ℝ := fun x => HighLaw28.phase k x ^ (m + 1)
  have hf : Poly (1 * (m + 1)) f := by
    simpa [f] using (phase_poly k).pow (m + 1)
  have hderiv : (fun x => ∑ i, H x i * D i f x) =
      fun x => ((m + 1 : ℕ) : ℝ) * (pairing H k x * HighLaw28.phase k x ^ m) := by
    funext x
    dsimp [f, pairing]
    simp_rw [D_phase_pow_succ]
    calc
      (∑ i, H x i * (((m + 1 : ℕ) : ℝ) * k i * HighLaw28.phase k x ^ m)) =
          ∑ i, ((m + 1 : ℕ) : ℝ) * (H x i * k i * HighLaw28.phase k x ^ m) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = ((m + 1 : ℕ) : ℝ) *
          (∑ i, H x i * k i * HighLaw28.phase k x ^ m) := by rw [Finset.mul_sum]
      _ = ((m + 1 : ℕ) : ℝ) * ((∑ i, H x i * k i) * HighLaw28.phase k x ^ m) := by
        congr 1
        rw [Finset.sum_mul]
  have hzero := hPoly (1 * (m + 1)) f hf
  rw [hderiv, integral_const_mul] at hzero
  have hc : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hzero).resolve_left hc

end GradDense28
end
end Landau.Sharp
