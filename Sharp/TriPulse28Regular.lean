module
public import Sharp.TriPulse28SpinBound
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

variable {E : Type*} [TopologicalSpace E] {a : E → ℝ} {k p z x : E → V}

@[fun_prop] theorem tilt_cont (ha : Continuous a) (hk : Continuous k) :
    Continuous (fun u => tilt (a u) (k u)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [tilt,cold,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> fun_prop

theorem cold_cont (ha : Continuous a) (hk : Continuous k) :
    Continuous (fun u => cold (a u) *ᵥ k u) := by
  simpa only [tilt,cold_flip,Pi.neg_apply,neg_neg] using tilt_cont ha.neg hk

@[fun_prop] theorem phase_cont (hk : Continuous k) (hx : Continuous x) :
    Continuous (fun u => phase (k u) (x u)) := by
  unfold phase
  fun_prop

@[fun_prop] theorem wave_cont (hk : Continuous k) (hx : Continuous x) :
    Continuous (fun u => TriLaw.wave (k u) (x u)) :=
  Pulse.wave_cont.comp (phase_cont hk hx)

@[fun_prop] theorem ray_cont (ha : Continuous a) (hk : Continuous k)
    (hp : Continuous p) (hz : Continuous z) (hx : Continuous x) :
    Continuous (fun u => ray (a u) (k u) (p u) (z u) (x u)) :=
  paired_cont ha (phase_cont hk hx) (phase_cont hp hx) (phase_cont hz hx)

theorem half_cont {f : E → Bool → ℂ} (hf : ∀ b, Continuous (fun u => f u b)) :
    Continuous (fun u => half (f u)) := ((hf false).add (hf true)).div_const _

theorem split_cont {f : E → Bool → ℝ} (hf : ∀ b, Continuous (fun u => f u b)) :
    Continuous (fun u => splitCost (f u)) := ((hf false).add (hf true)).div_const _

theorem spin_cont (ha : Continuous a) (hk : Continuous k) (hx : Continuous x) :
    Continuous (fun u => spinRate (a u) (k u) (x u)) := by
  apply half_cont
  intro j
  apply Continuous.add
  · exact ray_cont ha hk (hotP_cont j ha hk) (hotZ_cont j ha hk) hx
  apply half_cont
  intro b
  have hv := hot_cont j b ha hk
  exact ray_cont ha hv (coolP_cont ha hv) (coolZ_cont ha hv) hx

theorem cap_cont (hp : Continuous p) (hz : Continuous z) :
    Continuous (fun u => cap (p u) (z u)) := by
  unfold cap r2
  fun_prop

theorem spinCost_cont (ha : Continuous a) (hk : Continuous k) :
    Continuous (fun u => spinCost (a u) (k u)) := by
  apply split_cont
  intro j
  apply Continuous.add
  · exact cap_cont (hotP_cont j ha hk) (hotZ_cont j ha hk)
  apply split_cont
  intro b
  have hv := hot_cont j b ha hk
  exact cap_cont (coolP_cont ha hv) (coolZ_cont ha hv)

#print axioms spin_cont
#print axioms spinCost_cont

end TriPulse
end
end Landau.Sharp
