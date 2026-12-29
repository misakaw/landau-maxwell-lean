module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Intrinsic

abbrev Args := ℝ × ℝ × ℝ

variable {p : Args} {f : ℝ → ℝ → ℝ → ℝ} {ξ r θ : ℝ}

def value (f : ℝ → ℝ → ℝ → ℝ) (p : Args) := f p.1 p.2.1 p.2.2

def slopeX (f : ℝ → ℝ → ℝ → ℝ) (p : Args) := deriv (fun x => f x p.2.1 p.2.2) p.1
def direction : Args := (1,0,0)

theorem partial_deriv (h : DifferentiableAt ℝ (value f) p) :
    HasDerivAt (fun x => f x p.2.1 p.2.2)
      (fderiv ℝ (value f) p direction) p.1 := by
  have hi : HasDerivAt (fun x => (x,p.2)) direction p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact h.hasFDerivAt.comp_hasDerivAt p.1 hi

theorem partial_cont (h : ContDiffAt ℝ 1 (value f) p) : ContinuousAt (slopeX f) p := by
  have ha : ContinuousAt (fun z => fderiv ℝ (value f) z direction) p :=
    (h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  refine ha.congr ?_
  filter_upwards [h.eventually (by simp)] with z hz
  exact (partial_deriv (hz.differentiableAt one_ne_zero)).deriv.symm

theorem step_limit (hv : ContinuousAt (value f) (ξ,r,θ))
    {X R U : ℕ → ℝ} (hx : Tendsto X atTop (𝓝 ξ)) (hr : Tendsto R atTop (𝓝 r))
    (hu : Tendsto U atTop (𝓝 θ)) :
    Tendsto (fun i => f (X i) (R i) (U i)) atTop (𝓝 (f ξ r θ)) :=
  hv.tendsto.comp (hx.prodMk_nhds (hr.prodMk_nhds hu))

theorem partial_limit (hv : ContDiffAt ℝ 1 (value f) (ξ,r,θ))
    {X R U : ℕ → ℝ} (hx : Tendsto X atTop (𝓝 ξ)) (hr : Tendsto R atTop (𝓝 r))
    (hu : Tendsto U atTop (𝓝 θ)) :
    Tendsto (fun i => deriv (fun x => f x (R i) (U i)) (X i)) atTop
      (𝓝 (deriv (fun x => f x r θ) ξ)) :=
  (partial_cont hv).tendsto.comp (hx.prodMk_nhds (hr.prodMk_nhds hu))

#print axioms partial_deriv
#print axioms partial_limit

end Intrinsic
end
end Landau.Sharp
