module
public import Sharp.AlignLaw28
public import Sharp.ShiftMotion28Sample
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

variable [NeZero d] (E : Experiment d)

/-- On the common experiment the linear part of the affine solution
is unchanged on removing the isotropic Cartesian noise. -/
theorem same_response (μ : Measure (Space d)) (t : ℝ) (w : Space d) :
    (fun p => point E μ t w p - point E μ t 0 p) =ᵐ[E.P]
      fun p => Shift.source E μ t w p - Shift.source E μ t 0 p := by
  have hc {S : Walk.System d} (A : S.Affine) (x : Space d) :
      Cylinder (fun p => evalFrame (A.readFrame t p) x) :=
    ((A.frame_cylinder t).pair (Cylinder.const x)).comp evalFrame_cont
  have hX := (hc (physical_affine μ) w).sub (hc (physical_affine μ) 0)
  have hY := (hc (Shift.residual_affine μ) w).sub (hc (Shift.residual_affine μ) 0)
  have hb := E.bound_const (C := 0) ((hX.sub hY).comp (T := r2) smooth_r2.continuous)
    (fun _ => r2_nonneg _) (by
      refine Eventually.of_forall fun n => ?_
      simp only [System.Affine.frame_sample,Walk.physical,tagResidualSystem,Shift.maxwell_sample_diff,
        sub_self]
      simp [r2])
  exact ae_eq_of_r2 hb.1 hb.2

theorem location_cost (μ : Measure (Space d)) (t : ℝ) (x w : Space d) (s : ℝ) :
    (∫ p, r2 (point E μ t (x+s • w) p - (point E μ t x p+s • w)) ∂E.P) =
      s^2 * ∫ p, r2 (Shift.disturbance E μ t w p) ∂E.P := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [same_response E μ t w] with p hp
  have he : point E μ t (x+s • w) p - point E μ t x p =
      s • (point E μ t w p - point E μ t 0 p) :=
    E.flow_affine (physical_affine μ) t p x w s
  change point E μ t w p - point E μ t 0 p = _ at hp
  rw [← sub_sub,he,hp,← smul_sub,r2_smul]
  rfl

#print axioms same_response
#print axioms location_cost

end Align

end
end Landau.Sharp
