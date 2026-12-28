module
public import Sharp.PlaneGap28Shift
public import Sharp.ThinConcentration28
public import Sharp.AtomicWindow
public import Sharp.FixedBounds
public import Sharp.PlaneBox28Flow
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneGap28

open Landau.Dynamics Landau.Velocity.Atom PlaneMix PlaneBox PlaneTilt PlaneAxis PlaneHeat

theorem time_le_scale (ht : 0 < t) (ht' : t ≤ 1/2) : t ≤ scale t := by
  have h₁ : 1+2*t ≤ Real.exp (2*t) := by
    simpa only [add_comm (2*t)] using Real.add_one_le_exp (2*t)
  have hp : 0 < 1+2*t := by linarith
  have h₂ : Real.exp (-2*t) ≤ (1+2*t)⁻¹ := by
    have hneg : -2*t = -(2*t) := by ring
    rw [hneg,Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le hp h₁
  have hprod : 1 ≤ (1-t)*(1+2*t) := by
    nlinarith [mul_nonneg ht.le (by linarith : 0 ≤ 1-2*t)]
  have h₃ : (1+2*t)⁻¹ ≤ 1-t := by
    simpa only [one_div] using (div_le_iff₀ hp).2 hprod
  unfold scale
  linarith

/-- A uniform short-time upper bound with an explicit first-order deficit.
The least-diffusion branch is handled by the plane estimate; all remaining
initial laws are excluded by the uniform thin-concentration gap. -/
theorem all_laws_gap :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ ξ : Curve 2, MomentFlow ξ →
      ScaledD ξ t ≤ 3-scale t*(21/100-scale t/4) := by
  obtain ⟨ε,hε,hthin⟩ := Thin.strict_gap (d:=2) le_rfl (1/4) (by norm_num)
  have hcut : 0 < min (1/50) (2*ε) := by positivity
  filter_upwards [hthin,
    Shift.uniform_rays (d:=2) le_rfl (by norm_num : 0 < (1/20:ℝ)),
    self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hcut)]
    with t hthin hrays ht hsmall
  change t < min (1/50) (2*ε) at hsmall
  have ht' : t ≤ 1/2 := by
    have hs := min_le_left (1/50:ℝ) (2*ε)
    nlinarith
  have hx : scale t ≤ 1/25 := by
    calc
      scale t ≤ 2*t := Shift.scale_top t
      _ ≤ 2*(1/50) := by nlinarith [min_le_left (1/50:ℝ) (2*ε)]
      _ = 1/25 := by norm_num
  have hxe : scale t < 4*ε := by
    calc
      scale t ≤ 2*t := Shift.scale_top t
      _ < 2*(2*ε) := by nlinarith [min_le_right (1/50:ℝ) (2*ε)]
      _ = 4*ε := by ring
  intro ξ hn
  have hs : Standard (ξ 0) := hn.normal 0 le_rfl
  obtain ⟨j,hj,hmin⟩ := PlaneBox.principal hs
  let δ : ℝ := diffusivity (ξ 0) j
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    exact hs.diffusivity_nonneg le_rfl j
  have hδ1 : δ ≤ 1 := by simpa [δ] using hj
  have hxpos : 0 < scale t := (scale_range ht).1
  have hmargin_nonneg : 0 ≤ scale t*(21/100-scale t/4) := by
    nlinarith [hxpos, hx]
  by_cases hlarge : t/4 ≤ δ
  · have hlarge' : (1/4:ℝ)*t ≤ δ := by nlinarith [hlarge]
    have hgap := hthin ξ hn (fun i => hlarge'.trans (by simpa [δ] using hmin i))
    have hmarg : scale t*(21/100-scale t/4) ≤ ε := by
      have hfactor : 21/100-scale t/4 ≤ 1/4 := by nlinarith [hxpos.le]
      calc
        scale t*(21/100-scale t/4) ≤ scale t*(1/4) :=
          mul_le_mul_of_nonneg_left hfactor hxpos.le
        _ ≤ ε := by nlinarith [hxe]
    have hgap' : ScaledD ξ t ≤ 3-ε := by
      rw [show (3:ℝ) = (2:ℝ)+1 by norm_num]
      exact hgap
    linarith
  · have hsmallδ : δ < t/4 := lt_of_not_ge hlarge
    have htx : t ≤ scale t := time_le_scale ht ht'
    let y : ℝ := δ/scale t
    have hy0 : 0 ≤ y := div_nonneg hδ0 hxpos.le
    have hy : y < 1/4 := by
      dsimp [y]
      rw [div_lt_iff₀ hxpos]
      nlinarith
    have hxy : scale t*y = δ := by
      dsimp [y]
      exact (mul_div_cancel₀ δ hxpos.ne')
    have hdomain : PlaneHeat.Domain (u t) (scale t) y := by
      refine ⟨hxpos,?_,?_,hy0,?_⟩
      · linarith
      · unfold u scale
        ring
      · rw [hxy]
        exact hδ1
    have hsector : PlaneTilt.Sector (u t) (scale t) y := by
      refine ⟨hdomain,?_,?_⟩
      · linarith
      · nlinarith [hx, hy]
    have hu : diffusivity (ξ 0) j < 1 := by
      dsimp [δ] at hsmallδ
      have : t/4 < 1 := by linarith
      exact lt_of_lt_of_le hsmallδ (by linarith)
    obtain ⟨P,_,_,_⟩ := universal_realization (d:=2) le_rfl
    by_contra! hbad
    have hC : 0 ≤ 3-scale t*(21/100-scale t/4) := by
      nlinarith [hmargin_nonneg]
    obtain ⟨ρ,hρ,ha,hm,hbadρ⟩ :=
      atomic_violation P le_rfl hn ht hC hbad
    obtain ⟨S,_,A,hstart⟩ := ha.cloud hρ.prob
    have hA : Standard A.start := hstart.symm ▸ hρ
    have hδA : diffusivity A.start j = δ := by
      calc
        diffusivity A.start j = diffusivity ρ j := by rw [hstart]
        _ = diffusivity (ξ 0) j := by
          unfold diffusivity
          rw [hm j]
        _ = δ := rfl
    have hxyA : scale t*y = diffusivity A.start j := hxy.trans hδA.symm
    have huA : diffusivity A.start j < 1 := hδA.symm ▸ hu
    have hprob : IsProbabilityMeasure ρ := hρ.prob
    obtain ⟨hnA,heA⟩ := P.velocity_solution hρ le_rfl
    have he : P.pathLaw ρ 0 = A.start := heA.trans hstart.symm
    have hminA : MinDiffusion A.start (diffusivity A.start j) :=
      (PlaneMix.used_chord hA huA).1
    have hr := hrays j A.start hA hminA
    have hresult := PlaneTilt.shifted_gap P ht hsector hnA he hA hxyA huA hr
    exact hbadρ.not_ge hresult

theorem scaled_supremum_gap :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      scaledSupremum 2 t ≤ 3-scale t*(21/100-scale t/4) := by
  filter_upwards [self_mem_nhdsWithin,all_laws_gap] with t ht hh
  apply (fixed_bound_iff le_rfl ht).mpr
  intro ξ hw hn
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hv := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  exact hh _ hv

#print axioms all_laws_gap
#print axioms scaled_supremum_gap

end PlaneGap28

end
end Landau.Sharp
