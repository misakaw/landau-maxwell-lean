module
public import Sharp.TriEntropy28Advance
public import Sharp.TriEntropy28Accuracy
public import Sharp.TriEntropy28Start
public import Sharp.TriEntropy28Sweep
public import Sharp.TriEntropy28Return
public import Sharp.TriEntropy28Links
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
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

theorem Data.control (hd : Differential) (hm : Moments) (h : Data p v t s l η)
    (hs : s < 77/1521) (ht : ∀ i, Tests s l (v i)) : EstimatesOn p v t s l η := by
  refine ⟨h.start_control hd hm,fun _ hr => h.residual_bound hr,
    fun _ hr _ hz => h.return_control hd hm hr hz,?_,?_⟩
  · intro e he
    filter_upwards [h.turn_accuracy ht he] with M hM
    intro hr x hx
    exact ⟨_,_,_,h.turn_deriv hr.pos x,h.spin_range hr.pos,
      (le_abs_self _).trans (hM x hx),h.turn_bias hm hr x⟩
  · intro a ha e he
    filter_upwards [h.axial_accuracy ht ha he] with M hM
    intro x hx hr
    have hu : x ∈ Ioc (0:ℝ) s := ⟨ha.1.trans_le hx.1,hx.2⟩
    let F := advancing s (Rotation.root s) M x
    exact ⟨_,_,_,_,_,h.axial_deriv hd hs hu hr.pos,h.spin_range hr.pos,
      (le_abs_self _).trans (hM x hx),h.straight_bound hu hr F,
      h.axial_bias hm hu hr F,h.axial_feedback hm hu hr F⟩

/-- The strict upper endpoint used to differentiate in an open neighborhood
is already a consequence of the original counterexample window. -/
theorem strict_width (hs : Boost.inside t δ) : Pivot.scale t < 77/1521 := by
  rw [Pivot.scale]
  nlinarith only [hs.1,sq_nonneg (Axial.timeX t-1/39)]

def TaylorTest :=
  ∀ (s l : ℝ), s ∈ Ioc (0:ℝ) (77/1521) → l ∈ Icc (0:ℝ) (1/4) →
    s*l ≤ 1/200 → ∀ v : Tag, Tests s l v

theorem facing_of_calculus (hc : TimeLaw) (hd : Differential) (hm : Moments)
    (ht : TaylorTest) : FacingTest := by
  intro m _ B T hB _ hT hs
  have h := facing_data hB hT hs
  have he := h.control hd hm (strict_width hs) (fun i => ht _ _ h.left h.factor h.window.width _)
  exact Pivot.limit_at_time (profile_limit hc hB hT hs) (fun _ e => h.to_paths hc he e) hT hs

open Landau.Paper.TwoBeamAudit

theorem sharp_of_calculus (hc : TimeLaw) (hd : Differential) (hm : Moments)
    (ht : TaylorTest) : Twin.bestConstant 3 = 4 :=
  sharp_of_facing (facing_of_calculus hc hd hm ht)

#print axioms strict_width
#print axioms sharp_of_calculus

end TriEntropy
end
end Landau.Sharp
