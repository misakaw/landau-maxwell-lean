module
public import Sharp.PinForm29Ensemble
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace PinForm
variable {d : ℕ}

open ProbabilityTheory
open scoped NNReal Matrix BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ}
  {B : Fin q → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {o : Ω}
  {z u w : Space q} {a b c t : ℝ}
variable (E : Ensemble Ω q)

theorem rectified (i : Fin q) (a : ℝ) :
    stats E i a =ᵐ[E.law] bridgeStats (E.sample i) a :=
  (stats_meas (E.brown i) a).ae_eq_mk.symm

theorem vector_eq :
    ∀ᵐ o ∂E.law, vector E o =
      (2*Real.sqrt 2) • (fun i => meanPin (E.sample i) o : Space q) := by
  simp only [funext_iff]
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [rectified E i 0,rectified E i 1,pin_paths (E.brown i)] with o hz ho hp
  rw [vector,ho,hz,linear hp]
  rfl

theorem baseline_eq (w : Space q) :
    baseline E w =ᵐ[E.law] totalPin E.sample 0 w := by
  have he (i : Fin q) : ∀ᵐ o ∂E.law, evalStats (w i) (stats E i 0 o) =
      pinEnergy (realPin (E.sample i)) 0 (w i) o := by
    filter_upwards [rectified E i 0,pin_paths (E.brown i)] with o hz hp
    rw [hz,eval_bridgeStats hp]
  filter_upwards [ae_all_iff.mpr he] with o ho
  exact Finset.sum_congr rfl (fun i _ => ho i)

theorem expanded (z w : Space q) :
    ∀ᵐ o ∂E.law, flow E w z ((r2 z+z ⬝ᵥ w)/3) o = totalPin E.sample z (w-z) o := by
  have hh : ∀ᵐ o ∂E.law, ∀ i, Continuous (fun t => realPin (E.sample i) t o) :=
    ae_all_iff.mpr fun i => pin_paths (E.brown i)
  filter_upwards [vector_eq E,baseline_eq E w,hh] with o hv hb hp
  rw [flow,hv,hb]
  simp only [totalPin,dotProduct,r2,Pi.sub_apply,Pi.zero_apply,Pi.smul_apply,smul_eq_mul,
    ← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expand (hp i)]
  ring

theorem identity (c : ℝ) (z w : Space q) :
    ∀ᵐ o ∂E.law, variance E c z w o = c + totalPin E.sample z w o := by
  filter_upwards [expanded E z (z+w)] with o he
  rw [add_sub_cancel_left] at he
  rw [variance,guarded,he,max_eq_right (totalPin_nonneg _ _ _ _)]

#print axioms vector_eq
#print axioms identity

end PinForm
end
end Landau.Sharp
