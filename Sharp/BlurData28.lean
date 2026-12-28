module
public import Sharp.BlurCov28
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


/-- All relations here are on the diagonal of the covariance.
In particular the distributions of the labels need not be related. -/
structure Interpolation (ρ μ : Measure (Space d)) (a δ : ℝ) : Prop where
  dim : 2 ≤ d
  ref : Standard ρ
  input : Standard μ
  pos : 0 < a
  blend : a^2 = 1-δ
  diag : ∀ i, diagonal μ i = δ + a^2 * diagonal ρ i

theorem plane_data {μ : Measure (Space 2)} (hs : Standard μ) (j : Fin 2)
    (he : δ = diffusivity μ j) (h : δ < 1) :
    Interpolation (Moving.frame j) μ (Real.sqrt (1-δ)) δ :=
  ⟨le_rfl, Beams.standard j, hs, Real.sqrt_pos.mpr (sub_pos.mpr h),
    Real.sq_sqrt (sub_nonneg.mpr h.le), frame_interpolation le_rfl j he
      (fun i hi => (plane_side hs j i hi).trans he.symm) (Real.sq_sqrt (sub_nonneg.mpr h.le))⟩

variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}
    {V : World d → Space d} {i : Fin d}

variable (H : Interpolation ρ μ a δ)
include H

theorem Interpolation.mem (E : Experiment d) (ht : 0 < t) (i : Fin d) :
    MemLp (fun p => position E ρ a t p i) 2 (E.P.prod μ) :=
  position_mem E H.dim H.ref H.input H.pos ht i

theorem Interpolation.cov (E : Experiment d) (hu : 0 < s) (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) (mixed ρ δ i s t) (fun p =>
      position E ρ a s p i * position E ρ a t p i) :=
  cross E H.dim H.ref H.input H.pos H.blend H.diag hu ht i

theorem Interpolation.label (E : Experiment d) (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) (Real.exp (-2*t)*diagonal μ i)
      (fun p => p.2 i * position E ρ a t p i) := by
  have := H.input.prob
  have hi : Integrable (fun p => p.2 i * position E ρ a t p i) (E.P.prod μ) :=
    (clock_label_mem E H.input i).integrable_mul (H.mem E ht i)
  refine ⟨hi,?_⟩
  rw [integral_prod_symm _ hi,← ((H.input.mean_second i).scale (Real.exp (-2*t))).value]
  apply integral_congr_ae
  filter_upwards with z
  simp only [position,Pi.smul_apply,smul_eq_mul,integral_const_mul]
  rw [(point_mean E H.dim H.ref (a⁻¹ • z) ht i).value,Pi.smul_apply,smul_eq_mul]
  have := H.pos
  field_simp

omit H in
theorem diagonal_coordinate (E : Experiment d) (hd : 2 ≤ d) (hr : Standard ρ)
    (ht : 0 < t) (i : Fin d) :
    clockCoordinate ρ i t t = clockTemp ρ t i := by
  have := hr.prob
  have hv := Walk.solution hr hd zero_lt_one
  have he := evolution_zero (μ := ρ) (1:ℝ)
  have hx := clock_coordinate_mean E hv he ht ht i
  rw [clockTemp_eq hv he ht.le]
  exact hx.eq (((hv.normal t ht.le).mean_second i).preserving (clock_law E hv he ht))
    (fun _ => by simp only [sq])

theorem Interpolation.square (E : Experiment d) (ht : 0 < t) (i : Fin d) :
    Mean (E.P.prod μ) ((1-δ)*clockTemp ρ t i + δ*Real.exp (-2*t))
      (fun p => (position E ρ a t p i)^2) := by
  have he := H.cov E ht ht i
  rw [mixed,diagonal_coordinate E H.dim H.ref ht,
    show clockRate t t = 2*t by rw [clockRate,Real.mul_self_sqrt ht.le];ring] at he
  simpa only [sq,neg_mul] using he

#print axioms plane_data
#print axioms Interpolation.square

end Blur

end
end Landau.Sharp
