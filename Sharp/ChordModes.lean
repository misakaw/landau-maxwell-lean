module
public import Sharp.ChordMesh
public import Sharp.FisherClock
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

def offset (μ : Measure (Space d)) (i : Fin d) := diffusivity μ i-1
def damp (d : ℕ) := 4+2/order d
def angularWidth (d : ℕ) (t : ℝ) :=
  order d * (Real.exp (-(damp d)*t) - thermalFactor d t)
def meanWidth (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :=
  scale t + angularWidth d t * offset μ i

theorem damp_pos (hd : 2 ≤ d) : 0 < damp d := by
  have := order_pos hd
  unfold damp
  positivity

theorem offset_zero (hd : 2 ≤ d) (hs : Standard μ) : (∑ i, offset μ i) = 0 := by
  simp only [offset,Finset.sum_sub_distrib,hs.sum_diffusivity hd,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_self]

theorem angular_width_ode (hd : 2 ≤ d) (t : ℝ) :
    HasDerivAt (angularWidth d)
      (2*thermalFactor d t-damp d*angularWidth d t) t := by
  have ha := ((hasDerivAt_id' t).const_mul (-(damp d))).exp
  have hb := ((hasDerivAt_id' t).const_mul (-(relaxationRate d))).exp
  apply ((ha.sub hb).const_mul (order d)).congr_deriv
  unfold angularWidth thermalFactor
  have he : order d * (relaxationRate d-damp d) = 2 := by
    have := order_pos hd
    unfold relaxationRate damp
    field_simp
    unfold order
    ring
  linear_combination Real.exp (-(relaxationRate d)*t) * he

theorem scale_ode (t : ℝ) : HasDerivAt scale (2*1-2*scale t) t := by
  apply ((hasDerivAt_const t (1:ℝ)).sub (((hasDerivAt_id' t).const_mul (-2)).exp)).congr_deriv
  unfold scale
  ring

theorem prescribed_split (μ : Measure (Space d)) :
    prescribed μ = scalar (fun _ => 1) + oneMode (offset μ) (thermalFactor d) := rfl

theorem mean_energy [NeZero d] (hd : 2 ≤ d) (hs : Standard μ) (hh : 0 ≤ h)
    (k : ℕ) (i : Fin d) :
    (paths d k fun w => energyOf (prescribed μ) h w (e i)) =
      integrated 2 (fun _ => 1) h k + integrated (damp d) (thermalFactor d) h k * offset μ i := by
  simp only [prescribed_split,energy_add,Avg.add,scalar_mean hd hh,basis_r2,mul_one,
    mode_mean hd hh _ (offset_zero hd hs),diag_e,damp]

theorem mean_energy_limit [NeZero d] (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t)
    (i : Fin d) :
    Tendsto (fun n => paths d (n+1) fun w => energyOf (prescribed μ) (mesh t n) w (e i))
      refineNat (𝓝 (meanWidth μ t i)) := by
  have hl := integrated_limit (c := fun _ => 1) ht (show (0:ℝ) < 2 by norm_num)
    continuous_const (by simp [scale]) scale_ode
  have hc : Continuous (thermalFactor d) := by unfold thermalFactor; fun_prop
  have hr := integrated_limit ht (damp_pos hd) hc (by simp [angularWidth,thermalFactor])
    (angular_width_ode hd)
  simp only [mean_energy hd hs (mesh_pos ht _).le]
  exact hl.add (hr.mul_const (offset μ i))

#print axioms mean_energy_limit

end Chord

end
end Landau.Sharp
