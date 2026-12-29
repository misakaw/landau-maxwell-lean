module
public import Sharp.Lift29HotRows
public import Sharp.Lift29HotGain
public import Sharp.SplitHeat29Raw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable [NeZero d] {G : Profile} {A : Scheme d}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}
    {R : ι → Path d} {w : ι → Scalar d}

theorem Finish.raw (h : Finish G A B k t C R) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (q b : Space d) :
    2*A.u t*dissipationAt ν t ≤ C t +
      (balance (adjusted (prescribed B.start t) (A.u t)
        (liftAt k (hotMoment B k t R) (G.shift k t))) (A.p t) q b
        (tagInfo B (tagLogKernel B 0 t)) (clockTemp B.start t) (meanSq B.start t) (A.u t) -
        ∑ i, 2*G.shift k t i*tagInfo B (tagLogKernel B 0 t) i) +
      2*signed B k t R (tagLogKernel B 0 t) + paid B t R := by
  have hm : MinDiffusion B.start 0 := he ▸ min_zero hv
  have hu := tag_logs_of_deriv h.dim h.standard hm
    (fun j => tag_branch_derivative h.dim h.standard hm (B.z j)) h.positive
  let w := tagLogKernel B 0 t
  have hp (i : ι) : Tails (law (w i)) := (hu i).2 ▸ h.rich.tail (B.z i) t h.positive
  have hh := h.smooth hu (fun i => Dual.adjusted (w i) q b (center B t i))
    (fun i => (offset_poly _ _).smooth.sub (hu i).1.smooth)
    (fun i => (hp i).adjusted_lp (hu i).1 _ _ _)
  unfold w at hh
  rw [h.sum_scores hu,h.rows hu,tag_pool hv he h.positive,Profile.matrix,h.matrix_eq,
    gain_pool _ h.speed] at hh
  have hz := mul_le_mul_of_nonneg_left (gain_lower hv he h.positive hu)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.speed.le)
  rw [← balance_lift k _ _ _ _ _ _ _ _ _ h.speed]
  linarith only [hh,hz]

/-- The observable on the right is computed for individual kernels.
The left hand side is the actual dissipation of the entire mixture. -/
theorem Finish.matched (h : Finish G A B k t C R) (hv : MomentFlow ν)
    (he : ν 0 = B.start) (hm : ∀ i, 1/A.p t i = 2*G.shift k t i) :
    2*A.u t*dissipationAt ν t ≤ C t +
      ((∑ i, (2*Delta.α B.start k t (A.u t) 0 0 i -
        A.p t i*Delta.floor B.start k t (A.u t) (G.shift k t i) 0 i)) -
        benefit B.start k t (A.u t) (G.shift k t) (A.p t) (hotMoment B k t R)) +
      2*signed B k t R (tagLogKernel B 0 t) + paid B t R := by
  let H := liftAt k (hotMoment B k t R) (G.shift k t)
  have hr := h.raw hv he (tilt B.start k t (A.u t) H 0 (A.p t))
    (bias B.start k t (A.u t) H 0 (A.p t))
  unfold H at hr
  rw [enhanced h.dim h.standard h.positive k _ _ _ _ h.weights h.speed hm] at hr
  exact hr

#print axioms Finish.raw
#print axioms Finish.matched

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
