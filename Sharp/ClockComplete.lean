module
public import Sharp.ClockRectIntegral
public import Sharp.ClockDistance
public import Sharp.SpeedLimit
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}

open scoped Classical

def clockLp (P : Measure Ω) (f : Ω → ℝ) : Lp ℝ 2 P :=
  if h : MemLp f 2 P then h.toLp f else 0

theorem clockLp_ae (hf : MemLp f 2 P) : ⇑(clockLp P f) =ᵐ[P] f := by
  rw [clockLp,dite_eq_left_of_eq_true (eq_true hf)]
  exact hf.coeFn_toLp

theorem clockLp_dist {u v : Lp ℝ 2 P} (hu : ⇑u =ᵐ[P] f) (hv : ⇑v =ᵐ[P] g) :
    dist u v ^ 2 = ∫ p, (f p-g p)^2 ∂P := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u v,hu,hv] with w hw ha hb
  rw [Real.inner_apply,hw,Pi.sub_apply,ha,hb,sq]

theorem clockLp_complete {W : ℝ → Ω → ℝ}
    (hm : ∀ᶠ h in 𝓝[≠] (0:ℝ), MemLp (W h) 2 P)
    (hc : Tendsto (fun z : ℝ × ℝ => ∫ p, (W z.1 p - W z.2 p)^2 ∂P)
      clockFilter (𝓝 0)) :
    ∃ V : Ω → ℝ, MemLp V 2 P ∧
      Tendsto (fun h => ∫ p, (W h p - V p)^2 ∂P) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have hu : Cauchy (map (fun h => clockLp P (W h)) (𝓝[≠] (0:ℝ))) := by
    refine cauchy_map_iff.mpr ⟨inferInstance,Metric.uniformity_basis_dist.tendsto_right_iff.mpr ?_⟩
    intro ε he
    unfold clockFilter at hc
    filter_upwards [hc.eventually (gt_mem_nhds (sq_pos_of_pos he)),hm.prod_mk hm] with z hz h
    change dist (clockLp P (W z.1)) (clockLp P (W z.2)) < ε
    refine lt_of_pow_lt_pow_left₀ 2 he.le ?_
    rw [clockLp_dist (clockLp_ae h.1) (clockLp_ae h.2)]
    exact hz
  obtain ⟨u,hu⟩ := cauchy_map_iff_exists_tendsto.mp hu
  refine ⟨u,Lp.memLp u,?_⟩
  have hv := (hu.dist (tendsto_const_nhds (x := u))).pow 2
  rw [dist_self,zero_pow (by decide : 2 ≠ 0)] at hv
  refine hv.congr' ?_
  filter_upwards [hm] with h hh
  exact clockLp_dist (clockLp_ae hh) (EventuallyEq.refl _ _)

#print axioms clockLp_complete

end
end Landau.Sharp
