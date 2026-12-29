module
public import Sharp.March29Grid
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.ProjIcc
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

/-- Weighted integral estimate on any initial segment. -/
theorem weighted_estimate {g : ℝ → E} (hg : Continuous g) (ht : 0 ≤ t)
    (hd : 0 ≤ D) (hb : ∀ s ∈ Icc 0 t, ‖g s‖ ≤ D*(Real.exp (k*s)*k)) :
    Real.exp (-(k*t))*‖∫ s in (0:ℝ)..t, g s‖ ≤ D := by
  let f (s : ℝ) := D*Real.exp (k*s)
  let h (s : ℝ) := D*(Real.exp (k*s)*k)
  have hh : Continuous h := by unfold h; fun_prop
  have hp (s : ℝ) : HasDerivAt f (h s) s := by
    have he := (((hasDerivAt_id' s).const_mul k).exp.const_mul D)
    simpa only [mul_one,f,h] using he
  have him : (∫ s in (0:ℝ)..t, h s) = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hp s)
      (hh.intervalIntegrable 0 t)
  have hu : ‖∫ s in (0:ℝ)..t, g s‖ ≤ D*Real.exp (k*t) := by
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    refine (intervalIntegral.integral_mono_on ht (hg.norm.intervalIntegrable 0 t)
      (hh.intervalIntegrable 0 t) hb).trans ?_
    rw [him]
    exact sub_le_self _ (mul_nonneg hd (Real.exp_pos _).le)
  refine (mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

abbrev Trace (E : Type*) [TopologicalSpace E] := C(Icc (0:ℝ) 1, E)

def clamp (s : ℝ) := Set.projIcc 0 1 zero_le_one s

theorem clamp_cont : Continuous clamp := continuous_projIcc (h:=zero_le_one)

theorem clamp_at (hs : t ∈ Icc (0:ℝ) 1) : clamp t = ⟨t,hs⟩ :=
  Set.projIcc_of_mem _ hs

def driving (A : ℝ → E →L[ℝ] E) (k : ℝ) (f : Trace E) (s : ℝ) :=
  A (clamp s) (Real.exp (k*s) • f (clamp s))

theorem driving_cont (ha : ContinuousOn A (Icc 0 1)) (k : ℝ) (f : Trace E) :
    Continuous (driving A k f) :=
  ((continuousOn_iff_continuous_domRestrict.mp ha).comp clamp_cont).clm_apply
    ((show Continuous (fun s => Real.exp (k*s)) by fun_prop).smul
      (f.continuous.comp clamp_cont))

#print axioms weighted_estimate
#print axioms driving_cont

end March
end
end Landau.Sharp
