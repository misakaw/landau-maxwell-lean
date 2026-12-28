module
public import Sharp.BlurPosition28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}


theorem total_mem (E : Experiment d) (hd : 2 ≤ d) (hr : Standard ρ)
    (hs : Standard μ) (a : ℝ) (ht : 0 < t) :
    Integrable (fun p => r2 (position E ρ a t p)) (E.P.prod μ) := by
  have := hs.prob
  have hm := smooth_r2.continuous.measurable.comp (position_measurable E ρ a t)
  have hv (z : Space d) : Mean E.P (a^2 * clockGram ρ (a⁻¹ • z) t t)
      (fun w => r2 (position E ρ a t (w,z))) := by
    simp only [position,r2_smul]
    exact (point_gram E hd hr _ ht).scale _
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun z => (hv z).integrable,?_⟩
  have he (z : Space d) : (∫ w, ‖r2 (position E ρ a t (w,z))‖ ∂E.P) =
      a^2 * ((d:ℝ) + Real.exp (-clockRate t t) * ((a⁻¹)^2*r2 z-d)) := by
    simp only [Real.norm_eq_abs,abs_of_nonneg (r2_nonneg _)]
    rw [(hv z).value,clockGram_self hd hr ht.le,r2_smul]
  simp only [Function.comp_apply,he]
  exact ((integrable_const _).add
    (((hs.total.integrable.const_mul _).sub (integrable_const _)).const_mul _)).const_mul _

theorem position_mem (E : Experiment d) (hd : 2 ≤ d) (hr : Standard ρ)
    (hs : Standard μ) (_ha : 0 < a) (ht : 0 < t) (i : Fin d) :
    MemLp (fun p => position E ρ a t p i) 2 (E.P.prod μ) := by
  have hm := (measurable_pi_apply i).comp (position_measurable E ρ a t)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  refine (total_mem E hd hr hs a ht).mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact coord_sq (position E ρ a t p) i

theorem centered_mem (E : Experiment d) (hd : 2 ≤ d) (hr : Standard ρ)
    (hs : Standard μ) (ha : 0 < a) (ht : 0 < t) (i : Fin d) :
    MemLp (fun p => centered E ρ a t p i) 2 (E.P.prod μ) :=
  (position_mem E hd hr hs ha ht i).sub ((clock_label_mem E hs i).const_mul _)

#print axioms centered_mem

end Blur

end
end Landau.Sharp
