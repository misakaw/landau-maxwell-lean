module
public import Sharp.Chime29Even
public import Sharp.Chime29Levy
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}

open HighLaw28 (phase)
variable {μ : Measure (Space d)} {ρ : ℕ → Measure (Space d)} {n m : ℕ} {k : Space d}
open Landau.Sharp.Dual

def Moments (μ : Measure (Space d)) := ∀ ⦃n z⦄, Poly n z → Integrable z μ

def Converges (ρ : ℕ → Measure (Space d)) (μ : Measure (Space d)) :=
  ∀ ⦃n z⦄, Poly n z → Tendsto (fun i => ∫ x, z x ∂ρ i) atTop (𝓝 (∫ x, z x ∂μ))

def series (μ : Measure (Space d)) (k : Space d) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), coeff i * ((∫ x, phase k x^i ∂μ : ℝ) : ℂ)

def error (μ : Measure (Space d)) (k : Space d) (n : ℕ) :=
  ∫ x, bound n (phase k x) ∂μ

theorem term_int (h : Moments μ) (k : Space d) (n : ℕ) :
    Integrable (fun x => coeff n * (↑(phase k x^n : ℝ) : ℂ)) μ :=
  (h ((GradDense28.phase_poly k).pow n)).ofReal.const_mul _

theorem series_value (h : Moments μ) (k : Space d) (n : ℕ) :
    (∫ x, polyExp n (phase k x) ∂μ) = series μ k n := by
  unfold series polyExp
  rw [integral_finsetSum _ (fun i _ => term_int h k i)]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,integral_complex_ofReal]

theorem error_formula (μ : Measure (Space d)) (k : Space d) (n : ℕ) :
    error μ k n = (∫ x, phase k x^(orderAt n+1) ∂μ) / (orderAt n).factorial := by
  simp only [error,bound,integral_div]

theorem series_gap [IsFiniteMeasure μ] (h : Moments μ) (k : Space d) (n : ℕ) :
    dist (coordinateCharFun μ k) (series μ k (orderAt n)) ≤ error μ k n := by
  have ht : Integrable (fun x => Complex.exp (Complex.I * phase k x)) μ := by
    have hl : Continuous (fun x => Complex.exp (Complex.I * phase k x)) :=
      (continuous_const.mul (HighLaw28.phase_smooth k).continuous.ofReal).cexp
    exact (integrable_const (μ:=μ) (1:ℝ)).mono' hl.aestronglyMeasurable
      (ae_of_all _ fun x => by simp [Complex.norm_exp])
  have hs : Integrable (fun x => polyExp (orderAt n) (phase k x)) μ :=
    integrable_finsetSum _ (fun i _ => term_int h k i)
  have he : Integrable (fun x => bound n (phase k x)) μ :=
    (h ((GradDense28.phase_poly k).pow (orderAt n+1))).div_const _
  rw [coordinateCharFun_eq_integral,← series_value h,dist_eq_norm,← integral_sub ht hs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono (ht.sub' hs).norm he fun _ => bound_point _ _)

theorem Converges.series_limit (h : Converges ρ μ) (k : Space d) (n : ℕ) :
    Tendsto (fun i => series (ρ i) k n) atTop (𝓝 (series μ k n)) := by
  unfold series
  exact tendsto_finsetSum _ fun m _ =>
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (h ((GradDense28.phase_poly k).pow m))).const_mul (coeff m)

theorem Converges.error_limit (h : Converges ρ μ) (k : Space d) (n : ℕ) :
    Tendsto (fun i => error (ρ i) k n) atTop (𝓝 (error μ k n)) := by
  simp only [error_formula]
  exact (h ((GradDense28.phase_poly k).pow (orderAt n+1))).div_const _

#print axioms series_gap
#print axioms Converges.series_limit

end Chime
end
end Landau.Sharp
