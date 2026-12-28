module
public import Sharp.CenterWidths28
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

open Chord

theorem decay_tangent {x : ℝ} (hx : 0 ≤ x) :
    1 - 3*x ≤ (1+x)*Real.exp (-4*x) := by
  let f (s : ℝ) := (1+s)*Real.exp (-4*s) - (1 - 3*s)
  let g (s : ℝ) := 3 - (3+4*s)*Real.exp (-4*s)
  have hg : ∀ s, 0 ≤ s → 0 ≤ g s := by
    intro s hs
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (4*s)) (Real.exp_pos (-4*s)).le
    rw [← Real.exp_add,show 4*s + -4*s = 0 by ring,Real.exp_zero] at h
    unfold g
    nlinarith only [h,mul_nonneg hs (Real.exp_pos (-4*s)).le]
  have hf (s : ℝ) : HasDerivAt f (g s-0*f s) s := by
    apply ((((hasDerivAt_id' s).const_add 1).mul
      ((hasDerivAt_id' s).const_mul (-4)).exp).sub
      (((hasDerivAt_id' s).const_mul 3).const_sub 1)).congr_deriv
    simp only [zero_mul,sub_zero,g]
    ring
  exact sub_nonneg.mp (positive_forcing (L := 0) (f := f) (g := g) hx
    (by simp [f]) hf hg)

theorem ratio_tangent (hd : 2 ≤ d) (ht : 0 < t) :
    1 - 3*(normRate d*t) ≤ ratio d t := by
  apply le_trans _ (growth hd ht)
  have h := decay_tangent (mul_nonneg (normRate_pos hd).le ht.le)
  rwa [show -4*(normRate d*t) = -relaxationRate d*t by
    dsimp [normRate,relaxationRate]; ring] at h

theorem ratio_lift (hd : 2 ≤ d) (ht : 0 < t) :
    normRate d*t*thermalFactor d t ≤ ratio d t - thermalFactor d t := by
  linarith only [growth hd ht]

#print axioms ratio_tangent
#print axioms ratio_lift

end Center

end
end Landau.Sharp
