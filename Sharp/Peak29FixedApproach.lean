module
public import Sharp.Peak29FixedBand
public import Sharp.ThinSmooth28
public import Sharp.SharpStatement28
public import Sharp.ThinConcentration28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Peak

open Landau.Velocity.Atom

variable {m d : ℕ}

namespace Fixed
open Landau.Dynamics
variable {t a b c r δ : ℝ} {ν : Curve d} {x : Point m d}

open Landau.Paper.TwoBeamAudit

/-- The physical class approaches the sharp lower value inside every
positive time horizon and every positive tube around the space of lines. -/
theorem smooth_approach (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 < b) (hl : r < (d:ℝ)+1) :
    ∃ (f : ℝ → Space d → ℝ) (w : Space d) (t : ℝ),
      testData f ∧ r2 w = 1 ∧
        Thin.transverse (densityMeasure (f 0)) w < order d*b ∧
        t ∈ Ioo 0 a ∧ r < Thin.actual f t := by
  obtain ⟨ε,hε,he⟩ := Thin.strict_gap hd 1 zero_lt_one
  let η := min (((d:ℝ)+1)-r) ε
  have hη : 0 < η := lt_min (sub_pos.mpr hl) hε
  have hu := smooth_near_sharp hd hη
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min a b :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (lt_min ha hb))
  obtain ⟨t,ht,ht',hc,f,hf,hv⟩ := (hp.and (hh.and (he.and hu))).exists
  obtain ⟨ξ,k,w,hξ,hk,hw,hg,hx⟩ := Thin.realize hd hf
  have hD : diffusivity (ξ 0) k < t := by
    by_contra! h
    have hz := hc ξ hξ (fun i => by rw [one_mul];exact h.trans (hk.2.2 i))
    rw [hx _ ht,Thin.actual] at hz
    linarith only [hz,hv,show η ≤ ε from min_le_right _ _]
  refine ⟨f,w,t,hf,hw,?_,⟨ht,(lt_min_iff.mp ht').1⟩,?_⟩
  · rw [hg]
    exact mul_lt_mul_of_pos_left (hD.trans (lt_min_iff.mp ht').2) (order_pos hd)
  unfold Thin.actual
  linarith only [hv,show η ≤ ((d:ℝ)+1)-r from min_le_left _ _]

#print axioms smooth_approach

end Fixed
end Peak
end
end Landau.Sharp
