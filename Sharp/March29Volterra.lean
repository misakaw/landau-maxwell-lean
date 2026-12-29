module
public import Sharp.March29Weight
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March

open MeasureTheory
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k D t : ℝ} {A : ℝ → E →L[ℝ] E} {x : E}

variable [CompleteSpace E]

def liftIntegral (A : ℝ → E →L[ℝ] E) (x : E) (k : ℝ) (f : Trace E) (t : ℝ) :=
  x + ∫ s in (0:ℝ)..t, driving A k f s

theorem lift_deriv (ha : ContinuousOn A (Icc 0 1)) (x : E) (k : ℝ) (f : Trace E) (t : ℝ) :
    HasDerivAt (liftIntegral A x k f) (driving A k f t) t := by
  have hc := driving_cont ha k f
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add x

theorem lift_cont (ha : ContinuousOn A (Icc 0 1)) (x : E) (k : ℝ) (f : Trace E) :
    Continuous (liftIntegral A x k f) :=
  continuous_iff_continuousAt.mpr fun t => (lift_deriv ha x k f t).continuousAt

def volterra (ha : ContinuousOn A (Icc 0 1)) (x : E) (k : ℝ) (f : Trace E) : Trace E :=
  ⟨fun t => Real.exp (-(k*t.val)) • liftIntegral A x k f t,
   (show Continuous (fun t : Icc (0:ℝ) 1 => Real.exp (-(k*t.val))) by fun_prop).smul
     ((lift_cont ha x k f).comp continuous_subtypeVal)⟩

omit [CompleteSpace E] in
theorem driving_bound (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖A t‖ ≤ k/2) (f g : Trace E) (s : ℝ) :
    ‖driving A k f s - driving A k g s‖ ≤ (dist f g/2)*(Real.exp (k*s)*k) := by
  rw [driving,driving,← map_sub,← smul_sub]
  have hu := hb _ (clamp s).property
  have hp : 0 ≤ k/2 := (norm_nonneg _).trans hu
  refine ((A (clamp s)).le_opNorm _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,← dist_eq_norm_sub]
  calc
    _ ≤ k/2 * (Real.exp (k*s) * dist f g) :=
      mul_le_mul hu (mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _)
        (Real.exp_pos _).le) (by positivity) hp
    _ = _ := by ring

theorem volterra_distance (ha : ContinuousOn A (Icc 0 1)) (x : E)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖A t‖ ≤ k/2) (f g : Trace E) :
    dist (volterra ha x k f) (volterra ha x k g) ≤ dist f g/2 := by
  apply (ContinuousMap.dist_le (by positivity : 0 ≤ dist f g/2)).mpr
  intro t
  have hf := driving_cont ha k f
  have hg := driving_cont ha k g
  rw [dist_eq_norm_sub]
  change ‖Real.exp (-(k*t.val)) • liftIntegral A x k f t -
    Real.exp (-(k*t.val)) • liftIntegral A x k g t‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (Real.exp_pos _).le,
    liftIntegral,liftIntegral,add_sub_add_left_eq_sub,
    ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  exact weighted_estimate (hf.sub hg) t.property.1 (by positivity) fun s _ =>
    driving_bound hb f g s

#print axioms lift_deriv
#print axioms volterra_distance

end March
end
end Landau.Sharp
