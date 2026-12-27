module
public import Sharp.ClockCoordinate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable [NeZero d]

theorem clock_label_jump (μ : Measure (Space d)) (z : Space d) (i : Fin d)
    (a r : ℝ) (k : ℕ) (x : Space d) :
    uniform (fun u => z i*((clockSystem μ a).step r k u x i)) =
      clockEuler (2*a) 0 (fun _ => 0) r (z i*x i) k := by
  rw [uniform_pair]
  have hc (c : Channel d) :
      (z i*((clockSystem μ a).step r k (c,true) x i) +
       z i*((clockSystem μ a).step r k (c,false) x i))/2 =
       clockEuler (2*a) 0 (fun _ => 0) r (z i*x i) k := by
    simp only [System.step,System.jump,clockSystem,physical,maxwellSystem,move,
      ite_true,ite_false,Bool.false_eq_true,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,clockEuler]
    ring
  simp_rw [hc]
  exact uniform_const _ _

theorem clock_label_limit (μ : Measure (Space d)) (i : Fin d)
    (z : Space d) (ha : 0 < a) :
    Tendsto (fun n => clockObs μ z a a (fun x _ => z i*x i) n (n+1)) refineNat
      (𝓝 (Real.exp (-2*a) * (z i)^2)) := by
  have hh := clockObs_limit μ z a a (fun x _ => z i*x i)
    (L := 2*a) (D := 0) (g := fun _ => 0) (by positivity) continuous_const
    (fun r _ k x _ => clock_label_jump μ z i a r k x)
  simpa only [clockResponse,mul_zero,intervalIntegral.integral_zero,add_zero,
    ← neg_mul,sq] using hh

theorem clock_label_mem (E : Experiment d) (hs : Standard μ) (i : Fin d) :
    MemLp (fun p : World d => p.2 i) 2 (E.P.prod μ) :=
  by
    have := hs.prob
    exact (hs.velocity i).comp_measurePreserving measurePreserving_snd

theorem clock_label_mean (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ha : 0 < a) (i : Fin d) :
    Mean (E.P.prod μ) (Real.exp (-2*a)*diagonal μ i)
      (fun p => p.2 i * clockPosition E μ a p i) := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  exact clock_pass (f := fun z x _ => z i*x i) E hv he ha ha (fun _ => by fun_prop)
    (fun z x y => (clock_pair_dom z x i).trans (by linarith only [r2_nonneg y]))
    (fun z => clock_label_limit μ i z ha)
    ((hs.mean_second i).scale _)
    ((clock_label_mem E hs i).integrable_mul (clock_mem E hv he ha i))

#print axioms clock_label_mean

end
end Landau.Sharp
