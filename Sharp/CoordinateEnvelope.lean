module
public import Sharp.CoordinateSource
public import Landau.FlowDecay
@[expose] public section
namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ContDiff Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

variable {d : ℕ} {ν : Curve d} {r s a b : ℝ}
  {U : Path d} {M : ℝ → Fin d → ℝ} (i : Fin d)


namespace Envelope
variable (ν : Curve d) (r : ℝ) (hs : 0 < s)
include hs

theorem spin_score (k l j : Fin d) :
    Squared ν r s momentWeight (fun t => rot k l (D j (flowLog ν r s t))) := by
  have h₁ := square_scale (if j = k then 1 else 0 : ℝ) (score ν r l hs).enlarge
  have h₂ := square_scale (if j = l then 1 else 0 : ℝ) (score ν r k hs).enlarge
  refine (add_square (sub_square (mixed ν r k l j hs) h₁) h₂).congr fun t _ hn x => ?_
  have := hn.prob
  dsimp only [flowLog]
  rw [spin_D k l j (smooth_logMix (ν t) r hs) x]

theorem spin_defect (k l : Fin d) :
    Envelope ν r s momentWeight
      (fun t => coordinateRotationDefect (flowLog ν r s t) i k l) := by
  let a : ℝ := if i = k then 1 else 0
  let b : ℝ := if i = l then 1 else 0
  have hm (j) := add_square (spin_score ν r hs k l j) (mixed ν r k l j hs)
  have hp := product (score ν r i hs).enlarge
    (sub_square (square_scale a (hm l)) (square_scale b (hm k)))
  have hu (j) := product (score_product ν r i j hs).enlarge (rotation ν r k l hs)
  have hv := ((hu l).scale a).sub ((hu k).scale b)
  refine ((hp.add (hv.scale 2)).sub (spin_score ν r hs k l i)).congr fun t _ hn x => ?_
  have := hn.prob
  have h := smooth_logMix (ν t) r hs
  dsimp only [coordinateRotationDefect,coordinateChannelDefect,X,direction,Direction.act,flowLog]
  rw [show D i (rot k l (rot k l (logMix (ν t) r s))) x -
      rot k l (rot k l (D i (logMix (ν t) r s))) x =
      -(rot k l (rot k l (D i (logMix (ν t) r s))) x -
        D i (rot k l (rot k l (logMix (ν t) r s))) x) by ring,
    spin_shift_comm k l i x h]
  simp only [spin_D _ _ _ h]
  unfold a b
  ring

theorem translation_defect (j : Fin d) :
    Envelope ν r s momentWeight
      (fun t => coordinateChannelDefect (flowLog ν r s t) i (.inl j)) := by
  refine ((hessian ν r j i hs).enlarge.scale (-1)).congr fun t _ hn x => ?_
  have := hn.prob
  have hu := smooth_logMix (ν t) r hs
  dsimp only [coordinateChannelDefect,X,direction,Direction.act,flowLog]
  rw [D_comm i j x (smooth_D j hu),show D i (D j (logMix (ν t) r s)) =
      D j (D i (logMix (ν t) r s)) from funext (fun y => D_comm i j y hu)]
  ring

theorem axis_bound (hm : ∀ t, 0 ≤ t → Allowed (M t)) :
    Envelope ν r s momentWeight (fun t x => -coordinateLocalSource (fieldWeights M t)
      (flowLog ν r s t) (logRate (fieldWeights M t) (flowLog ν r s t)) i x) := by
  have ht := sum_all fun j => (translation_defect i ν r hs j).times_coeff hm j
  have hr := (half_sum fun k l => spin_defect i ν r hs k l).scale (1/order d)
  refine (((score ν r i hs).enlarge.add (ht.add hr)).scale 2).congr fun t _ hn x => ?_
  have := hn.prob
  have h := coordinate_source_channel_expansion (fieldWeights M t) i
    (smooth_logMix (ν t) r hs) x
  unfold fieldWeights at h ⊢
  rw [sum_weights] at h
  unfold flowLog coordinateRotationDefect
  linarith only [h]

#print axioms axis_bound
end Envelope

end
end Landau.Velocity
