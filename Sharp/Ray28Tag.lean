module
public import Sharp.Ray28Work
public import Sharp.ShiftVelocity28
public import Sharp.Weight28Ready
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

open Landau.Velocity.Walk

namespace Ray

variable [NeZero d]

def expect (μ : Measure (Space d)) (z : Space d) (t : ℝ) (f : Scalar d) :=
  ∫ x, f x ∂tagLaw μ z 1 t

def action (μ : Measure (Space d)) (z v : Space d) (t : ℝ) (f : Scalar d) :=
  deriv (fun a : ℝ => expect μ (z+a • v) t f) 0

theorem ray_law (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 < t) (z v : Space d) (a : ℝ) :
    MeasurePreserving (Shift.clockRay E μ t z v a) E.P (tagLaw μ (z+a • v) 1 t) := by
  rw [CommonLinear.heat hd hs ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩ _ zero_lt_one ht]
  exact Shift.clockRay_preserving E hd hs ht z v a

theorem action_pos (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (hr : Rich μ) (ht : 0 < t) (z v : Space d) (hf : Poly n f) :
    HasDerivAt (fun a : ℝ => expect μ (z+a • v) t f)
      (workPair E.P f (Shift.clockRay E μ t z v 0) (Shift.clockRayVelocity E μ t v)) 0 := by
  have hy := ray_law E hd hs ht z v
  have hx (b : ℝ) (i : Fin d) :
      RichMoments E.P (fun w => Shift.clockRay E μ t z v b w i) :=
    fun n => ((hr.tail _ _ ht).lp ((Poly.variable i).pow n)).comp_measurePreserving (hy b)
  have hg (i : Fin d) : MemLp (fun w => D i f (Shift.clockRay E μ t z v 0 w)) 2 E.P :=
    ((hr.tail _ _ ht).lp (hf.dx i)).comp_measurePreserving (hy 0)
  have hv (i : Fin d) : MemLp (fun w => Shift.clockRayVelocity E μ t v w i) 2 E.P := by
    have he : Shift.clockRayVelocity E μ t v =
        fun w => Shift.clockRay E μ t z v 1 w - Shift.clockRay E μ t z v 0 w := by
      funext w
      rw [Shift.clockRay_path,sub_zero,one_smul]
    rw [he]
    have hh : ∀ b, MemLp (fun w => Shift.clockRay E μ t z v b w i) 2 E.P :=
      fun b => ((hr.tail _ _ ht).lp (Poly.variable i)).comp_measurePreserving (hy b)
    exact (hh 1).sub (hh 0)
  have hh := derivative (Shift.clockRay_path E μ t z v) hx hg hv hf
  have he (a : ℝ) : expect μ (z+a • v) t f =
      ∫ w, f (Shift.clockRay E μ t z v a w) ∂E.P :=
    (Mean.preserving (f:=f) ⟨(hr.tail _ _ ht).poly hf,rfl⟩ (hy a)).value.symm
  simp_rw [he]
  exact hh

theorem expect_zero (μ : Measure (Space d)) (z : Space d) (f : Scalar d) :
    expect μ z 0 f = f z := by
  have he : tagLaw μ z 1 0 = Measure.dirac z := System.curve_zero _ _
  rw [expect,he,integral_dirac]

theorem action_zero (μ : Measure (Space d)) (z v : Space d) (hf : Poly n f) :
    HasDerivAt (fun a : ℝ => expect μ (z+a • v) 0 f) (∑ i, v i*D i f z) 0 := by
  simp_rw [expect_zero]
  have hh := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z
  rw [one_smul] at hh
  have he := (hf.smooth.differentiable (by simp) (z+(0:ℝ) • v)).hasFDerivAt
  simpa only [Function.comp_def,zero_smul,add_zero,fderiv_apply_sum] using
    he.comp_hasDerivAt 0 hh

#print axioms action_pos
#print axioms action_zero

end Ray

end Dual

end
end Landau.Sharp
