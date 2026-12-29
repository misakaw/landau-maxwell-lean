module
public import Sharp.TriPulse28Symbol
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

variable {μ ν : Measure V}

def transform (ν : Measure V) (k : V) := ∫ x, TriLaw.wave k x ∂ν

theorem wave_integrable (ν : Measure V) [IsFiniteMeasure ν] (k : V) :
    Integrable (TriLaw.wave k) ν := by
  exact (integrable_const (μ:=ν) (1:ℝ)).mono'
    (TriLaw.wave_continuous k).aestronglyMeasurable
    (ae_of_all _ (fun x => (Pulse.wave_norm (phase k x)).le))

theorem integrable_half {F : Bool → V → ℂ} (hf : ∀ b, Integrable (F b) ν) :
    Integrable (fun x => half (fun b => F b x)) ν :=
  ((hf false).add (hf true)).div_const 2

theorem integral_half {F : Bool → V → ℂ} (hf : ∀ b, Integrable (F b) ν) :
    (∫ x, half (fun b => F b x) ∂ν) = half (fun b => ∫ x, F b x ∂ν) := by
  simp only [half,integral_div,integral_add (hf false) (hf true)]

theorem integral_toss {F : Bool → Bool → Bool → V → ℂ}
    (hf : ∀ j b c, Integrable (F j b c) ν) :
    (∫ x, half (fun j => half (fun b => half (fun c => F j b c x))) ∂ν) =
    half (fun j => half (fun b => half (fun c => ∫ x, F j b c x ∂ν))) := by
  rw [integral_half (F:=fun j x => half (fun b => half (fun c => F j b c x)))
    (fun j => integrable_half (fun b => integrable_half (hf j b)))]
  apply congrArg half
  funext j
  rw [integral_half (F:=fun b x => half (fun c => F j b c x))
    (fun b => integrable_half (hf j b))]
  exact congrArg half (funext (fun b => integral_half (hf j b)))

theorem jump_identity (ν : Measure V) [IsFiniteMeasure ν] (hh : 0 ≤ h)
    (δ η q θ : ℝ) (k : V) :
    jump δ η q h θ k (transform ν) - transform ν (tilt θ k) =
      (h:ℂ) * ∫ x, symbol δ η q h θ k x ∂ν := by
  let F := fun j b c => TriLaw.wave (tilt (θ+signVal c (amp h)) (hot j b h k))
  have hf : ∀ j b c, Integrable (F j b c) ν := fun _ _ _ => wave_integrable _ _
  have hi : Integrable (fun x => jump δ η q h θ k (fun l => TriLaw.wave l x)) ν :=
    (integrable_half (fun j => integrable_half (fun b => integrable_half (hf j b)))).const_mul _
  have hl : jump δ η q h θ k (transform ν) =
      ∫ x, jump δ η q h θ k (fun l => TriLaw.wave l x) ∂ν := by
    rw [jump]
    simp only [jump,integral_const_mul]
    exact congrArg ((dampFactor δ η q h (tilt θ k) : ℂ) * ·) (integral_toss hf).symm
  rw [hl,transform,← integral_sub hi (wave_integrable ν _),← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ (symbol_identity hh δ η q θ k))

#print axioms jump_identity

end TriPulse
end
end Landau.Sharp
