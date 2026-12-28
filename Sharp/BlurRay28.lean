module
public import Sharp.BlurWork28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}


variable [NeZero d]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A density derivative along an initial-point ray can be evaluated on
any affine coupling of this family of point kernels. -/
theorem ray_work (hd : 2 ≤ d) (hs : Standard μ) (ht : 0 < t) (x v : Space d)
    (a c : ℝ) (X : ℝ → Ω → Space d) (W : Ω → Space d)
    (hf : HasDerivAt (fun q => entropyAt (tagLaw μ (x+q • v) 1) t) c a)
    (hfull : ∀ q, MeasurePreserving (X q) P (tagLaw μ (x+q • v) 1 t))
    (hpath : ∀ p q w, X q w - X p w = (q-p) • W w) :
    c = workPair P (logMix (tagResidualCurve μ 0 (x+a • v) t) 1 (bandClock d 0 t))
      (X a) W := by
  let β := bandClock d 0 t
  let R : ℝ → Measure (Space d) := fun q => tagResidualCurve μ 0 (x+q • v) t
  let F : ℝ → ℝ := fun q => entropyAt (tagLaw μ (x+q • v) 1) t
  let H : ℝ → ℝ := fun u =>
    (F (u+a) - F a) + u^2 * speedSq P W / (2*β) +
      (-u * workPair P (logMix (R a) 1 β) (X a) W)
  have hβ : 0 < β := bandClock_pos_of_pos hd le_rfl zero_le_one ht
  have hlin := tagResidualSystem_linear_solution hs hd le_rfl (hs.diffusivity_nonneg hd)
  have hprob : ∀ q, IsProbabilityMeasure (R q) := fun q => (hlin (x+q • v)).prob t ht.le
  have hmom : ∀ q, SecondMoments (R q) := fun q => (hlin (x+q • v)).second t ht.le
  have hpres : ∀ q, MeasurePreserving (X q) P (law (logMix (R q) 1 β)) := by
    intro q
    change MeasurePreserving (X q) P (law (logMix (tagResidualCurve μ 0 (x+q • v) t) 1
      (bandClock d 0 t)))
    rw [← Shift.kernel_zero hd hs ht]
    exact hfull q
  have hmin : IsLocalMin H 0 := by
    refine Filter.Eventually.of_forall fun u => ?_
    change H 0 ≤ H u
    have hdrop := Shift.logMix_path_drop hd β (a) (u+a) hβ hprob hmom X W hpath
      (hpres a) (hpres (u+a))
    have hmove0 : Moving.H (law (logMix (R a) 1 β)) = F a := by
      rw [← CommonLinear.heat hd hs ⟨le_rfl, zero_le_one,
        hs.diffusivity_nonneg hd⟩ (x+a • v) zero_lt_one ht]
      simp [F, Moving.H, entropyAt]
    have hmove1 : Moving.H (law (logMix (R (u+a)) 1 β)) = F (u+a) := by
      rw [← CommonLinear.heat hd hs ⟨le_rfl, zero_le_one,
        hs.diffusivity_nonneg hd⟩ (x+(u+a) • v) zero_lt_one ht]
      simp [F, Moving.H, entropyAt]
    rw [hmove0, hmove1] at hdrop
    have hdiff : u+a-a = u := by ring
    rw [hdiff] at hdrop
    simp [H]
    linarith only [hdrop]
  have hf' : HasDerivAt F c a := by simpa [F] using hf
  have hFa : HasDerivAt (fun u => F (u+a)) c 0 := by
    have hf'' : HasDerivAt F c (0+a) := by simpa using hf'
    convert hf''.comp 0 ((hasDerivAt_id' 0).add_const a) using 1
    · rfl
    · ring
  have hquad : HasDerivAt (fun u : ℝ => u^2 * speedSq P W / (2*β)) 0 0 := by
    simpa using (((hasDerivAt_id 0).pow 2).mul_const (speedSq P W)).div_const (2*β)
  have hlin' : HasDerivAt (fun u : ℝ => -u *
      workPair P (logMix (R a) 1 β) (X a) W)
      (-workPair P (logMix (R a) 1 β) (X a) W) 0 := by
    simpa using (hasDerivAt_id 0).neg.mul_const
      (workPair P (logMix (R a) 1 β) (X a) W)
  have hH : HasDerivAt H
      (c-workPair P (logMix (R a) 1 β) (X a) W) 0 := by
    convert ((hFa.sub_const (F a)).add hquad).add hlin' using 1
    ring
  have hz := hmin.hasDerivAt_eq_zero hH
  linarith only [hz]

#print axioms ray_work

end Blur

end
end Landau.Sharp
