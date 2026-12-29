module
public import Sharp.TriEntropy28Reorder
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt Landau.Sharp.Dual.Prompt.Pivot
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {k : Fin 3} {t : ℝ}

open Landau.Paper.TwoBeamAudit

/-- The only required orientation has the hottest axis first. The reduction
below applies this test to a moved cloud without changing its support size. -/
def FacingTest : Prop :=
  ∀ m : ℕ, m ≤ 10 → ∀ (B : Cloud (Fin m) 3) (t : ℝ),
    Standard B.start → MinDiffusion B.start (diffusivity B.start 0) →
    0 < t → Boost.inside t (diffusivity B.start 0) →
      deriv (Shift.cloudEnergy B 0 t) 1 ≤ Pivot.tilt t (diffusivity B.start 0)

theorem cap_facing {ξ : Curve 3} (hv : MomentFlow ξ) (hu : ξ 0 = A.start)
    (hA : Standard A.start) (hm : MinDiffusion A.start (diffusivity A.start k))
    (ht : 0 < t) (hs : Boost.inside t (diffusivity A.start k))
    (hg : deriv (Shift.cloudEnergy (facing A k) 0 t) 1 ≤ Pivot.tilt t (diffusivity A.start k)) :
    ScaledD ξ t ≤ 4 := by
  let P := (orth k).sim
  have hP : P.factor = 1 := rfl
  have hc : P.path 1 ξ 0 = (facing A k).start := by
    rw [P.path_zero,hu,facing,A.start_moved]
  have hs' : Standard (P.image 1 (ξ 0)) := by
    rw [← P.path_zero,hc]
    exact facing_standard hA k
  have hv' := P.standard_path zero_lt_one hv.toWeak hs'
  have hn : Normalized (ξ 0) := hu.symm ▸ hA.normalized
  rw [ScaledD,← (hv.toWeak.frame_at (static_estimate hv.dim) hn hP ht).2]
  exact Pivot.cap hv' hc ht (facing_min hm)
    (by rw [facing_zero];exact hs) (by rw [facing_zero];exact hg)

theorem sharp_of_facing (h : FacingTest) : Twin.bestConstant 3 = 4 := by
  obtain ⟨a,b,ha,_,hw⟩ := Boost.counterexample_iff
  have hl := (Twin.proposition_eight Early.h3).1
  norm_num at hl
  apply le_antisymm _ hl
  by_contra! he
  obtain ⟨E,_,_,_⟩ := universal_realization Early.h3
  obtain ⟨m,hc,B,j,u,hn,hm,_,ht,hs,hbad⟩ := (hw E).mp he
  obtain ⟨hv,hu⟩ := E.velocity_solution hn Early.h3
  have ht' := ha.trans ht
  have hh := h m hc (facing B j) u (facing_standard hn j) (facing_min hm) ht'
    (by rw [facing_zero];exact hs)
  rw [facing_zero] at hh
  exact hbad.not_ge (cap_facing hv hu hn hm ht' hs hh)

theorem original_of_facing (h : FacingTest) :
    ∀ f : ℝ → Space 3 → ℝ, testData f → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (Real.exp (2*t)-1)*Paper.production (f t) ≤ 4 := by
  obtain ⟨_,_,_,_,_,_,hh,hf,_⟩ := Boost.reduction
  exact hf.mpr (hh.mp (sharp_of_facing h))

#print axioms sharp_of_facing
#print axioms original_of_facing

end TriEntropy
end
end Landau.Sharp
