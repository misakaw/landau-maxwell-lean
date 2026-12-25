module
public import Sharp.RotationOrder
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
open Landau.Angular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ}
variable {u : Space d → ℝ} (M : Space d) (q : ℝ) (x : Space d)

def mixedCorrection (M : Space d) (u : Space d → ℝ) (x : Space d) : ℝ :=
  half fun i j => M j * (D i u x * D j (rot i j u) x) -
    M i * (D j u x * D i (rot i j u) x)

private theorem mixed_order (hu : ContDiff ℝ ∞ u) (i j : Fin d) :
    (∑ k, M k * (D k (rot i j u) x * rot i j (D k u) x +
      rot i j (D k u) x * D k (rot i j u) x)) =
      2 * ((∑ k, M k * (D k (rot i j u) x)^2) +
        (M j * (D i u x * D j (rot i j u) x) - M i * (D j u x * D i (rot i j u) x))) := by
  have he (k : Fin d) :
      M k * (D k (rot i j u) x * rot i j (D k u) x +
        rot i j (D k u) x * D k (rot i j u) x) =
      2 * (M k * (D k (rot i j u) x)^2 +
        ((if k = j then M k * (D i u x * D k (rot i j u) x) else 0) -
         (if k = i then M k * (D j u x * D k (rot i j u) x) else 0))) := by
    rw [spin_D i j k hu x]
    split_ifs <;> ring
  simp only [he,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem trace_blocks (hu : ContDiff ℝ ∞ u) :
    (fisherMatrix u M q x).trace =
      (∑ i, M i * D i (D i u) x) + 1/q * Rotation.T u x := by
  rw [trace_fields M q x hu,sum_weights]
  rfl

theorem trace_square_blocks (hu : ContDiff ℝ ∞ u) :
    ((fisherMatrix u M q x)*(fisherMatrix u M q x)).trace =
      cartBlock M u x + 2/q * (mixedBlock M u x + mixedCorrection M u x) +
      1/q^2 * (Rotation.N u x - ((d:ℝ)-2) * Rotation.V u x) := by
  rw [trace_square_fields M q x hu,sum_channels_twice M q
    (fun a b => X a (X b u) x * X b (X a u) x)]
  simp only [X,direction,Direction.act]
  have he (i j : Fin d) : D i (D j u) x * D j (D i u) x = (D i (D j u) x)^2 := by
    rw [D_comm j i x hu,pow_two]
  simp_rw [he,mixed_order M x hu]
  rw [half_mul,half_add,reversed_rotations x hu]
  unfold cartBlock mixedBlock mixedCorrection
  ring

variable [IsProbabilityMeasure (law u)] (h : Regular u)
include h

theorem mean_mixed_correction :
    Mean (law u) (half (crossCost u M)) (mixedCorrection M u) := by
  refine mean_half fun i j => ?_
  have hl := (mean_pair (h.score i) (h.grad i j j)).scale (M j)
  have hr := (mean_pair (h.score j) (h.grad i j i)).scale (M i)
  refine (hl.sub hr).change_value ?_
  rw [(h.identity_seven i j).1,(h.identity_seven i j).2]
  unfold crossCost Landau.Velocity.coupling
  ring

theorem mean_trace :
    Mean (law u) (-fisher u M q) (fun y => (fisherMatrix u M q y).trace) := by
  have hc (i : Fin d) : Mean (law u) (-info u i) (D i (D i u)) := by
    have hm := mean_pair (memLp_const 1) (h.hess i i)
    exact (hm.change_value (eq_neg_of_add_eq_zero_left (h.mean_hess i))).congr
      (fun y => one_mul _)
  have hr (i j : Fin d) : Mean (law u) (-energy u (rot i j u)) (rot i j (rot i j u)) := by
    have hm := mean_pair (memLp_const 1) (h.second i j i j)
    exact (hm.change_value (eq_neg_of_add_eq_zero_left (h.mean_spin i j))).congr
      (fun y => one_mul _)
  simp_rw [fun y => trace_blocks M q y h.smooth]
  refine ((Mean.univ fun i => (hc i).scale (M i)).add
    ((mean_half hr).scale (1/q))).change_value ?_
  simp only [half,fisher,Rotation.vMean,mul_neg,Finset.sum_neg_distrib]
  ring


/-- The mean of the trace of the matrix square, including the
commutator correction. It need not be nonnegative pointwise. -/
theorem mean_trace_square :
    Mean (law u) ((∑ i, ∑ j, M i*M j*diagonalEnergy u i j) +
      2/q * (half (costGrad u M) + half (crossCost u M)) +
      1/q^2 * (Rotation.nMean u - ((d:ℝ)-2) * Rotation.vMean u))
      (fun y => (fisherMatrix u M q y * fisherMatrix u M q y).trace) := by
  simp_rw [fun y => trace_square_blocks M q y h.smooth]
  exact ((h.mean_cart M).add (((h.mean_mixed M).add
    (mean_mixed_correction M h)).scale _)).add
    (((Rotation.mean_N h).sub ((Rotation.mean_V h).scale _)).scale _)

/-- Matrix identity for the rate already used in the weak solution theory.
It is proved from the spatial regularity of the slice. -/
theorem rate_identity (hq : 0 < q) (hd : q = (d:ℝ)-1) :
    Mean (law u) (fisher u M q + 3*((d:ℝ)/q) * (∑ i, (1-M i)*info u i) -
      (2*q-1)/q*(Rotation.vMean u/q) - phi u M q/2)
      (fun y => (fisherMatrix u M q y * fisherMatrix u M q y).trace) := by
  refine (mean_trace_square M q h).change_value ?_
  have he : (∑ i, bCoef M q i * info u i) =
      2 * (∑ i, M i * info u i) + 6 * ((d:ℝ)/q) * (∑ i, (1-M i)*info u i) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold bCoef
    field_simp
    rw [hd]
    ring
  unfold fisher phi
  rw [he]
  field_simp
  rw [hd]
  ring

omit [IsProbabilityMeasure (law u)] in
theorem mean_dot_score :
    Mean (law u) (∑ i, info u i) (fun y => dot (gradientOf u y) (gradientOf u y)) :=
  Mean.univ fun i => mean_pair (h.score i) (h.score i)

omit [IsProbabilityMeasure (law u)] in
theorem mean_area_score :
    Mean (law u) (Rotation.vMean u) (fun y => areaSq y (gradientOf u y)) := by
  simp_rw [fun y => areaSq_eq y (gradientOf u y)]
  exact Rotation.mean_V h

#print axioms trace_square_blocks
#print axioms mean_mixed_correction
#print axioms mean_trace
#print axioms mean_trace_square
#print axioms rate_identity
#print axioms mean_dot_score
#print axioms mean_area_score
end
end Landau.Sharp
