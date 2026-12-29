module
public import Sharp.SplitHeat29OrbitRows
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

namespace Orbit

open Landau.Velocity.Walk

variable [NeZero d] {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

variable {u : ι → Scalar d}

theorem Terminal.raw_score (h : Terminal G A B k t C) (E : Experiment d)
    (hu : TagLogs B t u) (q b : Space d) :
    2*A.u t * (∑ j, B.p j * Dual.gain (G.matrix A k t) (u j)) ≤
      C t + balance (G.matrix A k t) (A.p t) q b (tagInfo B u)
        (pool B.p (fun j => Velocity.diagonal (tagFlow B j t))) (meanSq B.start t) (A.u t)
      - 2*G.κ * Ray.response B.start k t q b +
      2*G.κ * (∑ j, B.p j * Ray.terminal E B.start (B.z j) (Shift.off k (B.z j)) t (u j)) -
      2*A.u t*toll k (pool B.p (fun j => Velocity.diagonal (tagFlow B j t))) (meanSq B.start t) q b +
      A.u t*totalSpin B u k := by
  have hp (i : ι) : Tails (law (u i)) := (hu i).2 ▸ h.rich.tail (B.z i) t h.positive
  have hh := h.smooth E hu (fun i => Dual.adjusted (u i) q b (center B t i))
    (fun i => (offset_poly _ _).smooth.sub (hu i).1.smooth)
    (fun i => (hp i).adjusted_lp (hu i).1 _ _ _)
  simp only [score,Profile.score,mul_add,Finset.sum_add_distrib,
    mul_left_comm (B.p _) (A.u t),mul_sub,mul_left_comm (B.p _) (2*G.κ),Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hh
  rw [h.rows hu,h.adjust E hu,h.side_sum hu] at hh
  linarith only [hh]

theorem Terminal.raw (h : Terminal G A B k t C) (hv : MomentFlow ν) (he : ν 0 = B.start)
    (hb : t ≤ 1/2 ∨ G.κ = 0) (q b : Space d) :
    2*A.u t * dissipationAt ν t ≤
      C t + balance (G.matrix A k t) (A.p t) q b (tagInfo B (tagLogKernel B 0 t))
        (clockTemp B.start t) (meanSq B.start t) (A.u t)
      - 2*G.κ * Ray.response B.start k t q b +
      2*G.κ * deriv (Shift.cloudEnergy B k t) 1 -
      2*A.u t*toll k (clockTemp B.start t) (meanSq B.start t) q b +
      A.u t*totalSpin B (tagLogKernel B 0 t) k -
      (∑ i, 2*G.shift k t i * tagInfo B (tagLogKernel B 0 t) i) := by
  obtain ⟨E,_,_,_⟩ := universal_realization h.dim
  have hm : MinDiffusion B.start 0 := he ▸ min_zero hv
  have hu := tag_logs_of_deriv h.dim h.standard hm
    (fun j => tag_branch_derivative h.dim h.standard hm (B.z j)) h.positive
  have hl := h.raw_score E hu q b
  have hs : 2*G.κ * (∑ j, B.p j * Ray.terminal E B.start (B.z j) (Shift.off k (B.z j)) t
      (tagLogKernel B 0 t j)) = 2*G.κ * deriv (Shift.cloudEnergy B k t) 1 := by
    rcases hb with hh|hh
    · rw [Ray.cloud_log E h.dim h.standard h.positive hh]
    simp [hh]
  rw [tag_pool hv he h.positive,hs] at hl
  have hx : G.matrix A k t = adjusted (prescribed B.start t) (A.u t) (G.shift k t) := by
    rw [Profile.matrix,h.matrix_eq]
  rw [hx,gain_pool _ h.speed] at hl
  rw [hx]
  have hz := mul_le_mul_of_nonneg_left (gain_lower hv he h.positive hu)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.speed.le)
  linarith only [hl,hz]

#print axioms Terminal.raw

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
