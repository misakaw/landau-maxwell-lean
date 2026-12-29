module
public import Sharp.SplitHeat29Rows
public import Sharp.SplitHeat29Gain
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

open Landau.Velocity.Walk

namespace Profile

variable [NeZero d] {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

theorem Terminal.raw (h : G.Terminal A B k t C) (hv : MomentFlow ν) (he : ν 0 = B.start)
    (hb : t ≤ 1/2 ∨ G.κ = 0) (q b : Space d) :
    2*A.u t * dissipationAt ν t ≤
      C t + balance (G.matrix A k t) (A.p t) q b (tagInfo B (tagLogKernel B 0 t))
        (clockTemp B.start t) (meanSq B.start t) (A.u t)
      - 2*G.κ * Ray.response B.start k t q b +
      2*G.κ * deriv (Shift.cloudEnergy B k t) 1 -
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
    rw [matrix,h.matrix_eq]
  rw [hx,gain_pool _ h.speed] at hl
  rw [hx]
  have hz := mul_le_mul_of_nonneg_left (gain_lower hv he h.positive hu)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h.speed.le)
  linarith only [hl,hz]

#print axioms Terminal.raw

end Profile

end SplitHeat
end Dual
end
end Landau.Sharp
