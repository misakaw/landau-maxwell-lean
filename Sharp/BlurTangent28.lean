module
public import Sharp.BlurLift28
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
    {V : World d → Space d} {ι : Type*} [Fintype ι] {A : Cloud ι d}
    {u : ι → Space d → ℝ} {i j : Fin d}


/-- Add the motion of the independent Gaussian. -/
def lift (V : World d → Space d) (c : ℝ) (p : Sample d) : Space d :=
  fun i => V p.1 i + c*p.2 i

theorem travel_lift (E : Experiment d) (ρ : Measure (Space d)) (a : ℝ)
    (δ t : ℝ) (hh : h ≠ 0) :
    travel (output E ρ a t) (lift (quotient E ρ a t h) (heatSlope δ t h)) h =
      move E ρ a (δ*scale t) δ (t+h) := by
  funext p i
  simp only [travel,output,lift,quotient,heatSlope,move,Pi.add_apply,Pi.sub_apply,
    Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

variable (H : Interpolation ρ A.start a δ)
include H

variable (hv : VelocityLimit E ρ A.start a t V)
include hv

omit H in
theorem VelocityLimit.section_velocity (k : ι) (i : Fin d) :
    MemLp (fun p => V p i) 2 (A.atAtom E k) := by
  obtain ⟨c,hc,hP⟩ := clock_atAtom_bound E A k
  exact (hv.1 i).of_measure_le_smul hc hP

theorem Interpolation.section_limit (ht : 0 < t) (k : ι) (i : Fin d) :
    Tendsto (fun h => ∫ p, (quotient E ρ a t h p i - V p i)^2 ∂A.atAtom E k)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  obtain ⟨c,hc,hP⟩ := clock_atAtom_bound E A k
  have hu := (hv.2 i).const_mul c.toReal
  rw [mul_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _))
    ?_ hu
  filter_upwards [clock_event ht zero_lt_one] with h hh
  have hi := ((H.quot_mem E ht hh.2.1 i).sub (hv.1 i)).integrable_sq
  have hp := integral_mono_measure hP (ae_of_all _ fun _ => sq_nonneg _) (hi.smul_measure hc)
  rw [integral_smul_measure,smul_eq_mul] at hp
  exact hp

theorem Interpolation.tangent (hδ : 0 < δ) (ht : 0 < t) (k : ι) :
    LawTangent (sectionLaw E A k (δ*scale t)) (tagFlow A k) t
      (output E ρ a t) (lift V (heatSpeed t)) := by
  have := clock_atAtom_prob E A k
  have hb := mul_pos hδ (scale_range ht).1
  refine ⟨H.output_law E k hδ ht,fun i => lift_mem hb i (hv.section_velocity k i) _,
    (fun h => lift (quotient E ρ a t h) (heatSlope δ t h)),?_,?_⟩
  · filter_upwards [clock_event ht zero_lt_one] with h hh
    rw [travel_lift E ρ a δ t hh.1]
    exact H.moving_law E k hb hδ hh.2.1
  intro i
  have hl := (H.section_limit hv ht k i).add
    ((((heat_limit hδ ht).sub_const (heatSpeed t)).pow 2).mul_const (δ*scale t))
  rw [sub_self,zero_pow (by norm_num : 2 ≠ 0),zero_mul,add_zero] at hl
  refine hl.congr' ?_
  filter_upwards [clock_event ht zero_lt_one] with h hh
  obtain ⟨c,hc,hP⟩ := clock_atAtom_bound E A k
  let f : World d → ℝ := fun p => quotient E ρ a t h p i - V p i
  have hf : MemLp f 2 (A.atAtom E k) :=
    ((H.quot_mem E ht hh.2.1 i).sub (hv.1 i)).of_measure_le_smul hc hP
  have hp : Mean (A.atAtom E k) (∫ p, (f p)^2 ∂A.atAtom E k)
      (fun p => (f p)^2) := ⟨hf.integrable_sq,rfl⟩
  refine ((lift_square hb i hf hp (heatSlope δ t h - heatSpeed t)).congr ?_).value.symm
  intro p
  dsimp only [lift,f]
  ring

#print axioms Interpolation.tangent

end Blur

end
end Landau.Sharp
