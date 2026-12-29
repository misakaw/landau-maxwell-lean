module
public import Sharp.TriPulse28Regular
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

def envelope (δ η q h θ : ℝ) (k : V) :=
  |dampRate δ η q h (tilt θ k)| + dampFactor δ η q h (tilt θ k) * spinCost h k

theorem symbol_bound (δ η q h θ : ℝ) (k x : V) :
    ‖symbol δ η q h θ k x‖ ≤ envelope δ η q h θ k * (1+r2 x) := by
  have hu : ‖TriLaw.wave (tilt θ k) x‖ = 1 := Pulse.wave_norm _
  have hv : 0 ≤ dampFactor δ η q h (tilt θ k) := (Real.exp_pos _).le
  have hr : r2 (cold θ *ᵥ x) = r2 x := by
    simpa only [tilt,cold_flip,neg_neg] using tilt_r2 (-θ) x
  have hs := spin_bound h k (cold θ *ᵥ x)
  rw [hr] at hs
  unfold symbol
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,hu,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hv,envelope,add_mul,mul_assoc]
  exact add_le_add (le_mul_of_one_le_right (abs_nonneg _)
    (le_add_of_nonneg_right (r2_nonneg x))) (mul_le_mul_of_nonneg_left hs hv)

variable {E : Type*} [TopologicalSpace E] {a b c : E → ℝ} {k x : E → V}

attribute [local fun_prop] Pulse.cont_decay spin_cont spinCost_cont cold_cont

@[fun_prop] theorem noise_cont (δ η : ℝ) (ha : Continuous a) (hb : Continuous b)
    (hk : Continuous k) : Continuous (fun u => noise δ η (a u) (b u) (k u)) := by
  unfold noise injection rho factor skew r2
  fun_prop

theorem envelope_cont (δ η : ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hk : Continuous k) :
    Continuous (fun u => envelope δ η (a u) (b u) (c u) (k u)) := by
  unfold envelope dampRate dampFactor
  fun_prop

theorem symbol_cont (δ η : ℝ) (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hk : Continuous k) (hx : Continuous x) :
    Continuous (fun u => symbol δ η (a u) (b u) (c u) (k u) (x u)) := by
  unfold symbol dampRate dampFactor
  fun_prop

#print axioms symbol_bound
#print axioms symbol_cont

end TriPulse
end
end Landau.Sharp
