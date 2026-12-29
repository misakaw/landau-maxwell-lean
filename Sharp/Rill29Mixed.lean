module
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Basic
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rill

variable {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ} {ξ r a : ℝ}
abbrev Plane := ℝ × ℝ
def sheet (f : ℝ → ℝ → ℝ) (z : Plane) := f z.1 z.2
def dotX (f : ℝ → ℝ → ℝ) (ξ r : ℝ) := deriv (fun s => f s r) ξ

theorem dx (hf : DifferentiableAt ℝ (sheet f) (ξ,r)) :
    HasDerivAt (fun t => f t r) (fderiv ℝ (sheet f) (ξ,r) (1,0)) ξ := by
  have hd : HasDerivAt (fun t => (t,r)) (1,0) ξ :=
    (hasDerivAt_id' ξ).prodMk (hasDerivAt_const _ _)
  exact hf.hasFDerivAt.comp_hasDerivAt (f:=fun t => (t,r)) ξ hd

theorem dr (hf : DifferentiableAt ℝ (sheet f) (ξ,r)) :
    HasDerivAt (f ξ) (fderiv ℝ (sheet f) (ξ,r) (0,1)) r := by
  have hd : HasDerivAt (fun t => (ξ,t)) (0,1) r :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' r)
  exact hf.hasFDerivAt.comp_hasDerivAt _ hd

theorem mixed (hf : ContDiffAt ℝ 2 (sheet f) (ξ,r))
    (hg : ∀ᶠ t in 𝓝 ξ, HasDerivAt (f t) (g t) r)
    (ha : HasDerivAt g a ξ) : HasDerivAt (dotX f ξ) a r := by
  let A := fderiv ℝ (sheet f)
  have hd : DifferentiableAt ℝ A (ξ,r) :=
    (hf.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have hv : ∀ᶠ z in 𝓝 (ξ,r), DifferentiableAt ℝ (sheet f) z := by
    filter_upwards [hf.eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have hx : HasDerivAt (fun t => (t,r)) (1,0) ξ :=
    (hasDerivAt_id' ξ).prodMk (hasDerivAt_const _ _)
  have hr : HasDerivAt (fun t => (ξ,t)) (0,1) r :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' r)
  have he : HasDerivAt (fun t => A (t,r) (0,1)) (fderiv ℝ A (ξ,r) (1,0) (0,1)) ξ := by
    simpa only [map_zero,add_zero,Function.comp_apply] using!
      (hd.hasFDerivAt.comp_hasDerivAt (f:=fun t => (t,r)) ξ hx).clm_apply (hasDerivAt_const _ (0,1))
  have hm : HasDerivAt (fun t => A (ξ,t) (1,0)) (fderiv ℝ A (ξ,r) (0,1) (1,0)) r := by
    simpa only [map_zero,add_zero,Function.comp_apply] using!
      (hd.hasFDerivAt.comp_hasDerivAt _ hr).clm_apply (hasDerivAt_const _ (1,0))
  have hq : a = fderiv ℝ A (ξ,r) (1,0) (0,1) := by
    apply ha.unique
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [hg,hx.continuousAt.eventually hv] with t ht ht'
    exact ht.unique (dr ht')
  have hs := hf.isSymmSndFDerivAt (by simp) (1,0) (0,1)
  rw [hq,show fderiv ℝ A (ξ,r) (1,0) (0,1) = fderiv ℝ A (ξ,r) (0,1) (1,0) from hs]
  refine hm.congr_of_eventuallyEq ?_
  filter_upwards [hr.continuousAt.eventually hv] with t ht
  exact (dx ht).deriv

#print axioms mixed

end Rill
end
end Landau.Sharp
