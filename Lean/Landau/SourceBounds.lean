module

public import Landau.EnvelopeIntegral

@[expose] public section

/-! Every summand of e and B admits a Gaussian upper bound. -/

namespace Landau.Velocity
open MeasureTheory Angular Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {d : ℕ} {ν : Curve d} {r s : ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}

namespace Envelope

theorem times_coeff (h : Envelope ν r s momentWeight U)
    (hm : ∀ t, 0 ≤ t → Allowed (M t)) (i : Fin d) :
    Envelope ν r s momentWeight (fun t x => M t i * U t x) := by
  refine h.times (C := d) (fun t ht _ => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg ((hm t ht).nonneg i),← (hm t ht).trace]
  exact Finset.single_le_sum (fun k _ => (hm t ht).nonneg k) (Finset.mem_univ i)

variable (ν : Curve d) (r : ℝ) (hs : 0 < s)
include hs

theorem correction_bound (i j : Fin d) :
    Envelope ν r s momentWeight (fun t x => correction (flowLog ν r s t) x i j) := by
  have hi := (score ν r i hs).enlarge
  have hj := (score ν r j hs).enlarge
  have h₁ := (product hj (mixed ν r i j i hs)).scale 2
  have h₂ := (product hi (mixed ν r i j j hs)).scale 2
  have h₃ := (product (rotation ν r i j hs) (hessian ν r i j hs).enlarge).scale 2
  refine ((((hj.sub hi).sub h₁).sub h₂).add h₃).congr fun t _ _ x => ?_
  unfold correction
  ring

variable (hm : ∀ t, 0 ≤ t → Allowed (M t))
include hm

theorem first_bound : Envelope ν r s momentWeight
    (fun t => firstBlock (M t) (order d) (flowLog ν r s t)) := by
  unfold firstBlock
  refine sum_all fun i => ?_
  have hp := (score ν r i hs).enlarge
  have hM := hp.times_coeff hm i
  refine (((hp.sub hM).scale (4*d/order d)).add (hM.scale 2)).congr fun t _ _ x => ?_
  unfold driftRate
  ring

theorem cart_bound : Envelope ν r s momentWeight
    (fun t => cartBlock (M t) (flowLog ν r s t)) := by
  unfold cartBlock
  refine sum_all fun i => sum_all fun j => ?_
  exact (((hessian ν r i j hs).enlarge.times_coeff hm j).times_coeff hm i).congr
    fun _ _ _ _ => (mul_assoc _ _ _).symm

theorem mixed_bound : Envelope ν r s momentWeight
    (fun t => mixedBlock (M t) (flowLog ν r s t)) :=
  half_sum fun i j => sum_all fun k => (mixed ν r i j k hs).times_coeff hm k

theorem adjust_bound : Envelope ν r s momentWeight
    (fun t => adjust (M t) (flowLog ν r s t)) := by
  unfold adjust
  refine half_sum fun i j => ?_
  have h := correction_bound ν r hs i j
  exact ((h.times_coeff hm i).sub (h.times_coeff hm j)).congr fun _ _ _ _ => (sub_mul _ _ _).symm

theorem finite_bound : Envelope ν r s momentWeight
    (fun t => finiteSource (M t) (order d) (flowLog ν r s t)) :=
  (((first_bound ν r hs hm).sub ((cart_bound ν r hs hm).scale 2)).sub
    ((mixed_bound ν r hs hm).scale (4/order d))).sub
    ((adjust_bound ν r hs hm).scale (2/order d))

theorem gamma_bound : Envelope ν r s momentWeight
    (fun t => gamma (fieldWeights M t) (flowLog ν r s t)) := by
  have h₁ := sum_all fun i => (score ν r i hs).enlarge.times_coeff hm i
  have h₂ := (half_sum fun i j => rotation ν r i j hs).scale (1/order d)
  refine (h₁.add h₂).congr fun t _ _ x => ?_
  unfold gamma carré fieldWeights
  rw [sum_weights]
  simp only [X,direction,Direction.act,pow_two]

end Envelope

namespace NormalizedWeak
variable (h : NormalizedWeak ν) (r : ℝ) (hs : 0 < s)
include h hs

theorem prepared {t : ℝ} (ht : 0 ≤ t) : Prepared (flowLog ν r s t) := by
  have hn := h.normal t ht
  let _ := hn.prob
  have hu := smooth_logMix (ν t) r hs
  exact ⟨hu,(hn.mixed_moments r hs).velocity,
    fun i => (Envelope.score ν r i hs).enlarge.square_mem ht hn hs (smooth_D i hu).continuous,
    fun i j => (Envelope.hessian ν r i j hs).enlarge.square_mem ht hn hs
      (smooth_D i (smooth_D j hu)).continuous,
    fun i j => (Envelope.rotation ν r i j hs).square_mem ht hn hs (smooth_rot i j hu).continuous,
    fun i j k => (Envelope.mixed ν r i j k hs).square_mem ht hn hs
      (smooth_D k (smooth_rot i j hu)).continuous⟩

end NormalizedWeak
end
end Landau.Velocity
