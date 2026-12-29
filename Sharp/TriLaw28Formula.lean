module
public import Sharp.HighLaw28Fourier
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace TriLaw

abbrev Point := Space 3

def wave (k x : Point) : ℂ :=
  Complex.exp (Complex.I * (HighLaw28.phase k x : ℂ))

def cosineCharacteristic (μ : Measure Point) (z k : Point) (t : ℝ) : ℝ :=
  pairing (tagLaw μ z 1 t) (HighLaw28.cosineWave k)

def sineCharacteristic (μ : Measure Point) (z k : Point) (t : ℝ) : ℝ :=
  pairing (tagLaw μ z 1 t) (HighLaw28.sineWave k)

def characteristic (μ : Measure Point) (z k : Point) (t : ℝ) : ℂ :=
  ∫ x, wave k x ∂tagLaw μ z 1 t

def generatorSymbol (M k x : Point) : ℂ :=
  (-((∑ i, M i * (k i)^2) + HighLaw28.angularFrequency k x) : ℂ) -
    2 * Complex.I * (HighLaw28.phase k x : ℂ)

def generatorIntegrand (M k x : Point) : ℂ := generatorSymbol M k x * wave k x

def generator (μ : Measure Point) (z k : Point) (t : ℝ) : ℂ :=
  ∫ x, generatorIntegrand (prescribed μ t) k x ∂tagLaw μ z 1 t

theorem wave_split (k x : Point) :
    wave k x = (HighLaw28.cosineWave k x : ℂ) + Complex.I * (HighLaw28.sineWave k x : ℂ) := by
  unfold wave HighLaw28.cosineWave HighLaw28.sineWave
  rw [show Complex.I * (HighLaw28.phase k x : ℂ) =
      (HighLaw28.phase k x : ℂ) * Complex.I by ring, Complex.exp_mul_I]
  simp [mul_comm]

theorem generatorIntegrand_split (M k x : Point) :
    generatorIntegrand M k x =
      (Landau.Velocity.backward M (HighLaw28.cosineWave k) x : ℂ) +
        Complex.I * (Landau.Velocity.backward M (HighLaw28.sineWave k) x : ℂ) := by
  rw [generatorIntegrand, generatorSymbol, wave_split]
  rw [HighLaw28.backward_cos_wave (by norm_num : 2 ≤ 3),
    HighLaw28.backward_sin_wave (by norm_num : 2 ≤ 3)]
  push_cast
  simp only [HighLaw28.cosineWave, HighLaw28.sineWave,
    Complex.ofReal_cos, Complex.ofReal_sin]
  linear_combination -(2 * (HighLaw28.phase k x : ℂ) *
    Complex.sin (HighLaw28.phase k x : ℂ)) * Complex.I_sq

theorem wave_continuous (k : Point) : Continuous (wave k) := by
  unfold wave HighLaw28.phase
  fun_prop

theorem generatorIntegrand_continuous (M k : Point) :
    Continuous (generatorIntegrand M k) := by
  have hp : Continuous (HighLaw28.phase k) :=
    (HighLaw28.phase_smooth k).continuous
  have ha : Continuous (fun x : Point => HighLaw28.angularFrequency k x) := by
    unfold HighLaw28.angularFrequency
    exact ((smooth_r2.continuous.mul continuous_const).sub (hp.pow 2)).div_const (order 3)
  have hc : Continuous (fun x : Point => (HighLaw28.phase k x : ℂ)) :=
    Complex.continuous_ofReal.comp hp
  have hw := wave_continuous k
  have hconst : Continuous (fun _ : Point => (2:ℂ) * Complex.I) := continuous_const
  have hcoef' : Continuous (fun x : Point =>
      -(((∑ i, M i * (k i)^2 : ℝ) : ℂ) + (HighLaw28.angularFrequency k x : ℂ)) -
        (2:ℂ) * Complex.I * (HighLaw28.phase k x : ℂ)) :=
    ((continuous_const.add (Complex.continuous_ofReal.comp ha)).neg).sub
      (hconst.mul hc)
  have hcoef : Continuous (fun x : Point => generatorSymbol M k x) := by
    simpa [generatorSymbol, Complex.ofReal_add] using hcoef'
  unfold generatorIntegrand
  exact hcoef.mul hw

end TriLaw
end
end Landau.Sharp
