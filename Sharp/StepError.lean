module
public import Sharp.SecantBound
public import Sharp.TangentIdentity
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

variable {U : Channel d → Ω → ℝ} {V : Ω → Space d}

theorem lifted_speed (P : Measure Ω) [IsProbabilityMeasure P] (V : Ω → Space d) (r : ℝ) (hs : 0 < s) :
    speedSq (P.prod (normalNoise d s)) (liftedVelocity V r) = r^2 * speedSq P V := by
  have := normalNoise_prob d hs
  rw [speedSq, speedSq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [liftedVelocity,Pi.smul_apply,smul_eq_mul,mul_pow]
  rw [integral_const_mul,integral_fun_fst (fun ω => (V ω i)^2),probReal_univ,one_smul]

theorem step_error (hv : MomentFlow ν) (ht : 0 < t) (hy : MeasurePreserving Y P (ν t))
    (hu : WeakScores P Y U) {B : ℝ} (n : ℕ)
    (hm : ∀ i, MemLp (fun ω => V ω i) 2 P) (hb : speedSq P V ≤ B) :
    -workPair (P.prod (normalNoise d (regS n))) (logMix (ν t) (regR n) (regS n))
      (observe Y (regR n)) (liftedVelocity V (regR n)) ≤
      tangentPair P U V + ∑ i, Real.sqrt (spread P (ν t) U n (.inl i))*Real.sqrt B := by
  rw [workPair,tangentPair,← Finset.sum_add_distrib,← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum
  intro i _
  have hi := (Finset.single_le_sum (f := fun j => ∫ ω, (V ω j)^2 ∂P)
    (fun j _ => integral_nonneg fun ω => sq_nonneg _) (Finset.mem_univ i)).trans hb
  have he := (abs_le.mp ((observed_velocity_error (hv.normal t ht.le) hy hu hm n i).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _)))).1
  linarith only [he]

theorem observed_step (hv : MomentFlow ν) (ht : 0 < t)
    {h : ℝ} (hh : 0 < h)
    (hz : MeasurePreserving (travel Y V h) P (ν (t+h))) (hrs : Rescaling r s) :
    MeasurePreserving (travel (observe Y r) (liftedVelocity V r) h) (P.prod (normalNoise d s))
      (law (logMix (ν (t+h)) r s)) := by
  have := (hv.normal (t+h) (by positivity)).prob
  have he : travel (observe Y r) (liftedVelocity V r) h = observe (travel Y V h) r := by
    funext z i
    simp only [observe,travel,liftedVelocity,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  exact observe_law (Y := travel Y V h) hz r hrs.2.1

end
end Landau.Sharp
