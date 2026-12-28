module
public import Sharp.BlurSection28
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


/-- The initial point stays unchanged. Only the noise response is scaled. -/
def position (E : Experiment d) (ρ : Measure (Space d)) (a t : ℝ)
    (p : World d) : Space d :=
  a • clockPosition E ρ t (p.1,a⁻¹ • p.2)

def centered (E : Experiment d) (ρ : Measure (Space d)) (a t : ℝ)
    (p : World d) : Space d := position E ρ a t p - Real.exp (-2*t) • p.2

theorem position_affine (E : Experiment d) (ρ : Measure (Space d)) (ha : 0 < a)
    (t : ℝ) (p : World d) :
    position E ρ a t p = clockPosition E ρ t p + (a-1) • clockPosition E ρ t (p.1,0) := by
  have h := E.flow_affine (clock_affine ρ t) 1 p.1 0 p.2 a⁻¹
  rw [zero_add] at h
  change clockPosition E ρ t (p.1,a⁻¹ • p.2) - clockPosition E ρ t (p.1,0) =
    a⁻¹ • (clockPosition E ρ t p - clockPosition E ρ t (p.1,0)) at h
  have hh := congrArg (a • ·) h
  rw [smul_inv_smul₀ ha.ne',smul_sub] at hh
  rw [position,sub_smul,one_smul]
  rw [sub_eq_iff_eq_add.mp hh]
  module

theorem position_measurable (E : Experiment d) (ρ : Measure (Space d)) (a t : ℝ) :
    Measurable (position E ρ a t) := by
  have hf : Measurable (fun p : World d => (p.1,a⁻¹ • p.2)) :=
    by fun_prop
  exact ((clock_meas E ρ t).comp hf).const_smul a

theorem section_mem (E : Experiment d) (hd : 2 ≤ d) (hs : Standard ρ)
    (a : ℝ) (z : Space d) (ht : 0 < t) (i : Fin d) :
    MemLp (fun w => position E ρ a t (w,z) i) 2 E.P :=
  (Shift.clock_section_mem E hd hs (a⁻¹ • z) t ht i).const_mul a

#print axioms position_affine

end Blur

end
end Landau.Sharp
