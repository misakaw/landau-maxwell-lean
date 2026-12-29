module
public import Sharp.SplitHeat29TangentOrigin
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

theorem Vh_zero (d : ℕ) : Vh d 0 = 0 := by simp [Vh,B_zero,R_zero]
theorem Vc_zero (d : ℕ) : Vc d 0 = 0 := by simp [Vc,B_zero,R_zero]
theorem slopeC_zero (d : ℕ) : slopeC d 0 = 1/2 := by simp [slopeC,(clock_zero 0).1]
theorem Nh_zero (d : ℕ) : Nh d 0 = 0 := by simp [Nh,Yh_zero,(clock_zero 0).1]
theorem Nc_zero (d : ℕ) : Nc d 0 = 0 := by simp [Nc,Yc_zero,B_zero,slopeC_zero]

theorem Vh_zero' (hd : 2 ≤ d) : HasDerivAt (Vh d) 4 0 := by
  have hq := order_pos hd
  apply (((Bc' 0).sub (R_zero' hd)).const_mul (order d)).congr_deriv
  rw [B_zero]
  unfold Axial.n
  field_simp
  ring

theorem Vc_zero' (hd : 2 ≤ d) : HasDerivAt (Vc d) (-4*beta d) 0 := by
  apply ((R_zero' hd).sub (Bc' 0)).congr_deriv
  rw [B_zero]
  unfold Axial.n beta
  ring

theorem slopeC_zero' (d : ℕ) :
    HasDerivAt (slopeC d) (-Axial.n (order d)) 0 := by
  apply ((X_zero'.const_mul (Axial.n (order d))).const_sub (1/2)).congr_deriv
  ring

theorem Nh_zero' (hd : 2 ≤ d) : HasDerivAt (Nh d) 4 0 := by
  apply ((Yh_zero' hd).add
    ((X_zero'.const_mul 2).mul ((Bc' 0).const_mul (-order d)))).congr_deriv
  rw [(clock_zero 0).1,B_zero]
  ring

theorem Nc_zero' (hd : 2 ≤ d) : HasDerivAt (Nc d) (-2*beta d) 0 := by
  apply ((Yc_zero' hd).sub ((slopeC_zero' d).mul (Bc' 0))).congr_deriv
  rw [B_zero,slopeC_zero]
  unfold Axial.n beta
  ring

theorem cold_error (hd : 2 ≤ d) :
    Tendsto (fun t => (Fc d t-coldFloor d t (1/2))/t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine Chord.first_limit (by norm_num [Fc,coldFloor,Nc_zero,Vc_zero,slopeC_zero,B_zero]) ?_
  have hh := ((Nc_zero' hd).const_mul (2*(1/2))).sub
    ((Vc_zero' hd).const_mul ((1/2)^2))
  apply ((Fc' d 0).sub (hh.add (((slopeC_zero' d).pow 2).mul (Bc' 0)))).congr_deriv
  simp only [Pi.pow_apply,slopeC_zero,B_zero]
  unfold Axial.n beta
  norm_num
  ring

#print axioms cold_error

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
