module
public import Sharp.TriPulse28Noise
public import Sharp.TriPulse28Zero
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

def dampFactor (δ η q h : ℝ) (k : V) := Real.exp (h * noise δ η q h k)
def dampRate (δ η q h : ℝ) (k : V) :=
  noise δ η q h k * Pulse.decay (h * noise δ η q h k)

def symbol (δ η q h θ : ℝ) (k x : V) : ℂ :=
  (dampRate δ η q h (tilt θ k):ℂ) * TriLaw.wave (tilt θ k) x +
    (dampFactor δ η q h (tilt θ k):ℂ) * spinRate h k (cold θ *ᵥ x)

def jump (δ η q h θ : ℝ) (k : V) (F : V → ℂ) :=
  (dampFactor δ η q h (tilt θ k):ℂ) * (half fun j => half fun b => half fun c =>
    F (tilt (θ+signVal c (amp h)) (hot j b h k)))

theorem damp_identity (δ η q h : ℝ) (k : V) :
    (h:ℂ) * (dampRate δ η q h k:ℂ) = (dampFactor δ η q h k:ℂ) - 1 := by
  have he : h * dampRate δ η q h k = dampFactor δ η q h k - 1 := by
    rw [dampRate,← mul_assoc,Pulse.mul_decay]
    rfl
  exact_mod_cast he

theorem tilt_add (a b : ℝ) (k : V) :
    tilt (a+b) k = tilt a (tilt b k) := by
  rw [tilt,tilt,tilt,add_comm a b,cold_add,Matrix.transpose_mul,Matrix.mulVec_mulVec]

theorem tilt_wave (θ : ℝ) (k x : V) :
    TriLaw.wave (tilt θ k) x = TriLaw.wave k (cold θ *ᵥ x) := by
  rw [TriLaw.wave,tilt_phase]
  rfl

theorem symbol_identity (hh : 0 ≤ h) (δ η q θ : ℝ) (k x : V) :
    jump δ η q h θ k (fun l => TriLaw.wave l x) - TriLaw.wave (tilt θ k) x =
      (h:ℂ) * symbol δ η q h θ k x := by
  have he (c j b : Bool) :
      TriLaw.wave (tilt (θ+signVal c (amp h)) (hot j b h k)) x =
        TriLaw.wave (cool c h (hot j b h k)) (cold θ *ᵥ x) := by
    rw [tilt_add,tilt_wave]
    rfl
  simp only [jump,he]
  rw [spin_step hh,← tilt_wave θ k x,symbol]
  linear_combination -TriLaw.wave (tilt θ k) x * (damp_identity δ η q h (tilt θ k))

theorem tilt_angular (θ : ℝ) (k x : V) :
    angularFrequency k (cold θ *ᵥ x) = angularFrequency (tilt θ k) x := by
  have hr : r2 (cold θ *ᵥ x) = r2 x := by
    simpa only [tilt,cold_flip,neg_neg] using tilt_r2 (-θ) x
  rw [angularFrequency,angularFrequency,tilt_phase,hr,tilt_r2]

theorem symbol_zero {μ : Measure V} (ha : Aligned μ δ η) (t θ : ℝ) (k x : V) :
    symbol δ η (Real.exp (-t/2)) 0 θ k x =
      2 * TriLaw.generatorIntegrand (prescribed μ t) (tilt θ k) x := by
  rw [symbol,spin_zero,← tilt_wave θ k x,tilt_angular,← tilt_phase θ k x]
  simp only [dampRate,dampFactor,zero_mul,Pulse.decay_zero,mul_one,Real.exp_zero,
    noise_zero ha,TriLaw.generatorIntegrand,TriLaw.generatorSymbol]
  push_cast
  ring

#print axioms symbol_identity
#print axioms symbol_zero

end TriPulse
end
end Landau.Sharp
