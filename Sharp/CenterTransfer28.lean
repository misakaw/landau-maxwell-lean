module
public import Sharp.ThinElliptic28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom

open Landau.Paper.TwoBeamAudit

theorem projected (h : Standard μ) (w : Space d) :
    (∫ v, (vdot w v)^2 ∂μ) = ∑ i, diagonal μ i * (w i)^2 := by
  have h1 := Mean.univ fun i => Mean.univ fun j =>
    (h.mean_raw i j).scale (w i * w j)
  have he (v : Space d) : (vdot w v)^2 =
      ∑ i, ∑ j, w i * w j * (v i * v j) := by
    rw [vdot,sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp_rw [he]
  rw [h1.value]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · change w i * w i * Landau.Velocity.diagonal μ i = _
    ring
  · intro j _ hj
    rw [h.diagonalized i j hj.symm,mul_zero]
  simp


theorem away (hd : 2 ≤ d) (hs : Standard μ) (hb : ∀ i, b ≤ diffusivity μ i) :
    Thin.Away μ b := by
  intro w hw
  rw [Thin.transverse_eq hs.normalized,projected hs,le_sub_comm]
  calc
    _ ≤ ∑ i, ((d:ℝ) - order d*b) * (w i)^2 := by
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [le_sub_comm,mul_comm]
      exact (le_div_iff₀ (order_pos hd)).mp (hb i)
    _ = _ := by rw [← Finset.mul_sum,← r2,hw,mul_one]

theorem regular (hv : MomentFlow ν) (hb : MinDiffusion (ν 0) b) (hr : Rescaling r s) :
    Thin.Away (densityMeasure (flowDensity ν r s 0)) b := by
  apply away hv.dim (hv.smoothed_standard hr 0 le_rfl)
  intro i
  rw [flowDensity,(hv.normal 0 le_rfl).coeff_mix hv.dim hr,smoothedCoeff]
  calc
    b = r^2*b+s*b := by rw [← add_mul,hr.2.2,one_mul]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hb.2.2 i) (sq_nonneg _))
      (mul_le_of_le_one_right hr.2.1.le hb.2.1)

theorem flow_le (hv : MomentFlow ν) (hb : MinDiffusion (ν 0) b) (ht : 0 < t) :
    ScaledD ν t ≤ Thin.restricted d b t := by
  obtain ⟨hf,he⟩ := hv.canonical (static_estimate hv.dim) ht
  have hs : Standard (densityMeasure (canonicalDensity (ν t))) := he ▸ hv.normal t ht.le
  have hu : closedD (canonicalDensity (ν t)) ≤ Thin.supD d b t := by
    apply le_of_tendsto (hf.closedD_limit hs hv.dim)
    filter_upwards with n
    rw [regDensity,← he]
    have hh := (same_class hv.dim).mpr (Twin.flow_smooth hv (rescaling_reg n))
    refine le_iSup_of_le _ (le_iSup_of_le hh (le_iSup_of_le (regular hv hb
      (rescaling_reg n)) ?_))
    rw [Paper.production_eq (hh.1.slices t ht.le)]
    exact le_rfl
  exact mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (Thin.sup_finite hv.dim ht b) hu) (Peak.exp_pos ht).le

theorem relaxed_le [NeZero d] {m : ℕ} {x : Peak.Point m d}
    (hd : 2 ≤ d) (hx : Peak.Valid x) (hb : b ∈ Icc (0:ℝ) 1)
    (hm : ∀ i, b < Thin.delta x i) (ht : 0 < t) :
    Peak.value x t ≤ Thin.restricted d b t := by
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  obtain ⟨B,hs,hu⟩ := Peak.approachable_of_valid hx
  apply le_of_tendsto (Peak.convergence hd E hs hu ht (τ := fun _ => t) tendsto_const_nhds)
  have he : ∀ᶠ n in atTop, ∀ i, b < Thin.delta (Peak.code (B n)) i := by
    rw [eventually_all]
    exact fun i => (((Thin.delta_cont i).tendsto x).comp hu).eventually (lt_mem_nhds (hm i))
  filter_upwards [he] with n hn
  obtain ⟨hv,h₀⟩ := E.velocity_solution (hs n) hd
  apply flow_le hv _ ht
  refine ⟨hb.1,hb.2,fun i => ?_⟩
  rw [h₀,← Thin.delta_code]
  exact (hn i).le

#print axioms flow_le
#print axioms relaxed_le

end Center

end
end Landau.Sharp
