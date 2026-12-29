module
public import Sharp.PinForm29Expand
public import Sharp.NormalTest
public import Sharp.RealPin
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Trace29Pin
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {q : ℕ}
  {B : Fin q → ℝ≥0 → Ω → ℝ}

def average (B : ℝ≥0 → Ω → ℝ) (ω : Ω) := PinForm.meanPin B ω

omit [MeasurableSpace Ω] in
theorem average_eq (X : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    average X ω = ∫ t in (0:ℝ)..1, (1-t) * realPin X t ω := rfl

theorem kernelPair_meanPin :
    kernelPair (fun t : ℝ => 1-t) (fun t => 1-t) = 1/45 := by
  unfold kernelPair
  have hinner (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) :
      (∫ t in (0:ℝ)..1, (1-s)*(1-t)*pinKernel s t) =
        (1-s)^2*(s^2/2-s^3/3)+s*(1-s)*(1-s)^3/3 := by
    have hf : Continuous (fun t : ℝ => (1-s)*(1-t)*pinKernel s t) := by
      unfold pinKernel
      fun_prop
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 s) (hf.intervalIntegrable s 1)]
    have hl : (∫ t in (0:ℝ)..s, (1-s)*(1-t)*pinKernel s t) =
        (1-s)^2 * (s^2/2-s^3/3) := by
      have heq : (∫ t in (0:ℝ)..s, (1-s)*(1-t)*pinKernel s t) =
          ∫ t in (0:ℝ)..s, (1-s)^2*(t-t^2) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hs.1]
        intro t ht
        dsimp [pinKernel]
        rw [min_eq_right ht.2]
        ring
      rw [heq, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_sub
        (show IntervalIntegrable (fun t : ℝ => t) volume 0 s by
          exact (by fun_prop : Continuous fun t : ℝ => t).intervalIntegrable 0 s)
        ((by fun_prop : Continuous fun t : ℝ => t^2).intervalIntegrable 0 s),
        integral_id, integral_pow]
      norm_num
    have hr : (∫ t in s..1, (1-s)*(1-t)*pinKernel s t) =
        s*(1-s)*(1-s)^3/3 := by
      have heq : (∫ t in s..1, (1-s)*(1-t)*pinKernel s t) =
          ∫ t in s..1, s*(1-s)*(1-t)^2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hs.2]
        intro t ht
        dsimp [pinKernel]
        rw [min_eq_left ht.1]
        ring
      rw [heq, intervalIntegral.integral_const_mul]
      have hpoly : (fun t : ℝ => (1-t)^2) = fun t => 1-2*t+t^2 := by funext t; ring
      rw [hpoly, intervalIntegral.integral_add, intervalIntegral.integral_sub,
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_id, integral_pow]
      norm_num
      ring
      all_goals apply Continuous.intervalIntegrable; fun_prop
    rw [hl,hr]
  have hcont : Continuous (fun s : ℝ => (1-s)*(1-s)^2*(s^2/2-s^3/3) +
      (1-s)*s*(1-s)*(1-s)^3/3) := by fun_prop
  have houter : (∫ s in (0:ℝ)..1,
      ((1-s)^2*(s^2/2-s^3/3)+s*(1-s)*(1-s)^3/3)) = 1/45 := by
    have hp : (fun s : ℝ => (1-s)^2*(s^2/2-s^3/3)+s*(1-s)*(1-s)^3/3) =
        fun s => (1/3)*s+(-5/6)*s^2+(2/3)*s^3+(-1/6)*s^4 := by funext s; ring
    rw [hp, intervalIntegral.integral_add, intervalIntegral.integral_add,
      intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow, integral_pow, integral_pow]
    norm_num
    all_goals apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_congr]
  · exact houter
  intro s hs
  simpa only [Function.comp_apply, one_mul] using hinner s (by simpa using hs)

theorem average_scalar (i : Fin q) (hB : ∀ i, IsBrownianReal (B i) P) :
    AEMeasurable (average (B i)) P ∧
    MemLp (average (B i)) 2 P ∧
    (∫ ω, average (B i) ω ∂P) = 0 ∧
    (∫ ω, (average (B i) ω)^2 ∂P) = 1/45 := by
  let X : ℝ → Ω → ℝ := realPin (B i)
  have hX := pin_process (hB i)
  have hpath := pin_paths (hB i)
  have hmean (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (∫ ω, X t ω ∂P) = 0 := pin_mean (hB i) t
  have hcov (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      cov[X s, X t; P] = pinKernel s t := pin_covariance (hB i) s hs t ht
  have hK : Continuous (Function.uncurry pinKernel) := by
    unfold Function.uncurry pinKernel
    fun_prop
  have hI := process_integral hX hpath hmean hcov hK
    (f := fun t : ℝ => 1-t) (by fun_prop)
  have hImeas : AEMeasurable (average (B i)) P := by
    change AEMeasurable (fun ω => ∫ t in (0:ℝ)..1, (1-t)*realPin (B i) t ω) P
    exact hI.1
  have hlaw : P.map (average (B i)) = gaussianReal 0 (1/45 : ℝ≥0) := by
    apply Measure.ext_of_charFun
    funext ξ
    rw [charFun_apply_real, integral_map hImeas (by fun_prop)]
    have hscaled := process_integral hX hpath hmean hcov hK
      (f := fun t : ℝ => ξ*(1-t)) (by fun_prop)
    have hcongr : (fun ω => unitWave (ξ*average (B i) ω)) =ᵐ[P]
        (fun ω => unitWave (∫ t in (0:ℝ)..1, (ξ*(1-t))*X t ω)) := by
      filter_upwards with ω
      congr 1
      rw [average_eq]
      symm
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp [X]
      ring
    have hcongr' : (fun ω => Complex.exp (↑ξ * ↑(average (B i) ω) * Complex.I)) =ᵐ[P]
        (fun ω => unitWave (∫ t in (0:ℝ)..1, (ξ*(1-t))*X t ω)) := by
      simpa [unitWave, Complex.ofReal_mul, mul_assoc] using hcongr
    rw [integral_congr_ae hcongr', hscaled.2]
    have hscale : (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
        (ξ*(1-s))*(ξ*(1-t))*pinKernel s t) = ξ^2*(1/45) := by
      have hfactor : (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
          (ξ*(1-s))*(ξ*(1-t))*pinKernel s t) = ξ^2 *
            (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, (1-s)*(1-t)*pinKernel s t) := by
        have hi (s : ℝ) : (∫ t in (0:ℝ)..1,
            (ξ*(1-s))*(ξ*(1-t))*pinKernel s t) =
              (ξ^2*(1-s))*(∫ t in (0:ℝ)..1, (1-t)*pinKernel s t) := by
          calc
            _ = ∫ t in (0:ℝ)..1, (ξ^2*(1-s))*((1-t)*pinKernel s t) := by
              apply intervalIntegral.integral_congr
              intro t ht
              ring
            _ = _ := intervalIntegral.integral_const_mul _ _
        calc
          _ = ∫ s in (0:ℝ)..1, (ξ^2*(1-s))*(∫ t in (0:ℝ)..1, (1-t)*pinKernel s t) := by
            apply intervalIntegral.integral_congr
            intro s hs
            exact hi s
          _ = _ := by
            have hi2 (s : ℝ) : (1-s)*(∫ t in (0:ℝ)..1, (1-t)*pinKernel s t) =
                ∫ t in (0:ℝ)..1, (1-s)*(1-t)*pinKernel s t := by
              calc
                _ = (1-s)*(∫ t in (0:ℝ)..1, (1-t)*pinKernel s t) := rfl
                _ = ∫ t in (0:ℝ)..1, (1-s)*((1-t)*pinKernel s t) :=
                  (intervalIntegral.integral_const_mul _ _).symm
                _ = _ := by congr 1; funext t; ring
            calc
              ∫ s in (0:ℝ)..1, (ξ^2*(1-s))*(∫ t in (0:ℝ)..1, (1-t)*pinKernel s t) =
                  ξ^2 * (∫ s in (0:ℝ)..1, (1-s)*(∫ t in (0:ℝ)..1, (1-t)*pinKernel s t)) := by
                    rw [show (fun s : ℝ => (ξ^2*(1-s))*(∫ t in (0:ℝ)..1, (1-t)*pinKernel s t)) =
                        fun s => ξ^2*((1-s)*(∫ t in (0:ℝ)..1, (1-t)*pinKernel s t)) by funext s; ring,
                      intervalIntegral.integral_const_mul]
              _ = ξ^2 * (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1,
                  (1-s)*(1-t)*pinKernel s t) := by congr 1; apply intervalIntegral.integral_congr; intro s hs; exact hi2 s
      rw [hfactor, ← kernelPair, kernelPair_meanPin]
    rw [charFun_gaussianReal, hscale]
    norm_num [Complex.ofReal_exp]
    congr 1
    ring
  have hgaussMem : MemLp id 2 (gaussianReal 0 (1/45 : ℝ≥0)) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have hmem : MemLp (average (B i)) 2 P := by
    apply (memLp_two_iff_integrable_sq hImeas.aestronglyMeasurable).mpr
    have hsq := hgaussMem.integrable_sq
    have hsq' : Integrable (fun x : ℝ => x^2) (P.map (average (B i))) := by
      rw [hlaw]
      exact hsq
    have hmap := (integrable_map_measure
      (by fun_prop : Measurable fun x : ℝ => x^2).aestronglyMeasurable hImeas).mp hsq'
    change Integrable (fun ω => (average (B i) ω)^2) P
    convert hmap using 1
    rfl
  have hgaussSq : (∫ x : ℝ, x^2 ∂gaussianReal 0 (1/45 : ℝ≥0)) = 1/45 := by
    have hv : Var[id; gaussianReal 0 (1/45 : ℝ≥0)] = 1/45 := by
      rw [variance_id_gaussianReal]
      norm_num
    rw [variance_eq_integral (X := id) (μ := gaussianReal 0 (1/45 : ℝ≥0))
      measurable_id'.aemeasurable] at hv
    simpa [integral_id_gaussianReal] using hv
  have hmean0 : (∫ ω, average (B i) ω ∂P) = 0 := by
    rw [← integral_map hImeas (measurable_id'.aestronglyMeasurable), hlaw]
    exact integral_id_gaussianReal
  have hsqInt : (∫ ω, (average (B i) ω)^2 ∂P) = 1/45 := by
    rw [← integral_map hImeas (by fun_prop : Measurable fun x : ℝ => x^2).aestronglyMeasurable,
      hlaw]
    exact hgaussSq
  exact ⟨hImeas,hmem,hmean0,hsqInt⟩

end Trace29Pin
end
end Landau.Sharp
