module
public import Sharp.TriPulse28Gaussian
public import Sharp.TriEntropy28Compact
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

open TriGauss TriEntropy Landau.Velocity.Walk
open scoped ENNReal

variable {n : ℕ} {w : Fin n → ℝ} {Q : Fin n → TriGauss.Mat}

theorem prob (hp : TriEntropy.Proper w Q) (Y : Fin n → V) :
    IsProbabilityMeasure (densityMeasure (TriEntropy.law w Q Y)) := by
  constructor
  rw [densityMeasure,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hp.integrable Y) (ae_of_all _ (fun x => (hp.pos Y x).le)),
    hp.integral,ENNReal.ofReal_one]

theorem normal_integrable_wave {P : TriGauss.Mat} (hp : P.PosDef) (k Y : V) :
    Integrable (fun x => (normal P Y x:ℂ)*TriLaw.wave k x) := by
  have hu : ∀ᵐ x ∂volume, ‖TriLaw.wave k x‖ ≤ 1 :=
    ae_of_all _ fun x => (Pulse.wave_norm (phase k x)).le
  exact ((normal_integrable hp Y).ofReal.bdd_mul
    (TriLaw.wave_continuous k).aestronglyMeasurable hu).congr
      (ae_of_all _ fun _ => mul_comm _ _)

theorem mixture_transform (hp : TriEntropy.Proper w Q) (Y : Fin n → V) (k : V) :
    transform (densityMeasure (TriEntropy.law w Q Y)) k =
      ∑ i, (w i:ℂ) * (atten (Q i) k * TriLaw.wave k (Y i)) := by
  rw [transform,densityMeasure,integral_withDensity_eq_integral_toReal_smul
    ((hp.smooth Y).continuous.measurable.ennreal_ofReal) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he (x : V) :
      (ENNReal.ofReal (TriEntropy.law w Q Y x)).toReal • TriLaw.wave k x =
      ∑ i, (w i:ℂ) * ((normal (Q i) (Y i) x:ℂ) * TriLaw.wave k x) := by
    rw [ENNReal.toReal_ofReal (hp.pos Y x).le]
    change (TriEntropy.law w Q Y x:ℂ) * TriLaw.wave k x = _
    rw [TriEntropy.law,AngleMix.density,Complex.ofReal_sum,Finset.sum_mul]
    simp only [Complex.ofReal_mul,TriEntropy.kernel,mul_assoc]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ =>
    (normal_integrable_wave (hp.spd i) k (Y i)).const_mul (w i:ℂ))]
  exact Finset.sum_congr rfl fun i _ => by rw [integral_const_mul,normal_transform (hp.spd i)]

#print axioms prob
#print axioms mixture_transform

end TriPulse
end
end Landau.Sharp
