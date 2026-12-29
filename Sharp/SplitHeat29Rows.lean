module
public import Sharp.SplitHeat29Smooth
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

variable {u : ι → Scalar d}

theorem Terminal.rows (h : G.Terminal A B k t C) (hu : TagLogs B t u)
    (M q b : Space d) :
    (∑ j, B.p j * Dual.terminal M (A.p t) (A.u t) (u j)
      (Dual.adjusted (u j) q b (center B t j))) =
      balance M (A.p t) q b (tagInfo B u)
        (pool B.p (fun j => Velocity.diagonal (tagFlow B j t))) (meanSq B.start t) (A.u t)
      - 2*A.u t * ∑ j, B.p j * Dual.gain M (u j) := by
  have hz (j : ι) : B.p j * Dual.terminal M (A.p t) (A.u t) (u j)
      (Dual.adjusted (u j) q b (center B t j)) = B.p j *
        (∑ i, rowValue (A.p t i) (A.u t) (M i) ((1/order d)*others q i-2*q i)
          (q i) (b i) (info (u j) i) (Velocity.diagonal (tagFlow B j t) i)
            ((center B t j i)^2)) - 2*A.u t * (B.p j * Dual.gain M (u j)) := by
    have hy := CommonLinear.prescribed_law h.dim h.standard (dirac_second (B.z j)) zero_lt_one
    have hx : IsProbabilityMeasure (tagFlow B j t) := hy.prob _ h.positive.le
    have : IsProbabilityMeasure (law (u j)) := (hu j).2 ▸ hx
    have hp : Tails (law (u j)) := (hu j).2 ▸ h.rich.tail (B.z j) t h.positive
    have hm := center_mean h.dim h.standard h.positive.le j
    rw [(hu j).2] at hm
    rw [(hu j).2,hp.terminal_adjusted h.dim (hu j).1 _ _ q b _ hm,mul_sub,
      mul_left_comm (B.p j) (2*A.u t)]
  simp only [hz,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [balance_pool B.total M (A.p t) q b (fun j => info (u j))
    (fun j => Velocity.diagonal (tagFlow B j t)) (fun j i => (center B t j i)^2),center_pool]
  rfl

theorem Terminal.adjust (h : G.Terminal A B k t C) (E : Experiment d)
    (hu : TagLogs B t u) (q b : Space d) :
    (∑ j, B.p j * Ray.terminal E B.start (B.z j) (Shift.off k (B.z j)) t
      (Dual.adjusted (u j) q b (center B t j))) =
      Ray.response B.start k t q b -
        ∑ j, B.p j * Ray.terminal E B.start (B.z j) (Shift.off k (B.z j)) t (u j) := by
  rw [← Ray.offset_side E h.dim h.standard h.rich h.positive,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold Dual.adjusted
  rw [Ray.terminal_sub E h.dim h.standard h.rich h.positive _ _
    (offset_poly _ _) (hu j).1 (hu j).2,mul_sub]

theorem Terminal.raw_score (h : G.Terminal A B k t C) (E : Experiment d)
    (hu : TagLogs B t u) (q b : Space d) :
    2*A.u t * (∑ j, B.p j * Dual.gain (G.matrix A k t) (u j)) ≤
      C t + balance (G.matrix A k t) (A.p t) q b (tagInfo B u)
        (pool B.p (fun j => Velocity.diagonal (tagFlow B j t))) (meanSq B.start t) (A.u t)
      - 2*G.κ * Ray.response B.start k t q b +
      2*G.κ * (∑ j, B.p j * Ray.terminal E B.start (B.z j) (Shift.off k (B.z j)) t (u j)) := by
  have hp (i : ι) : Tails (law (u i)) := (hu i).2 ▸ h.rich.tail (B.z i) t h.positive
  have hh := h.smooth E hu (fun i => Dual.adjusted (u i) q b (center B t i))
    (fun i => (offset_poly _ _).smooth.sub (hu i).1.smooth)
    (fun i => (hp i).adjusted_lp (hu i).1 _ _ _)
  simp only [score,mul_sub,mul_left_comm (B.p _) (2*G.κ),Finset.sum_sub_distrib,
    ← Finset.mul_sum] at hh
  rw [h.rows hu,h.adjust E hu] at hh
  linarith only [hh]

#print axioms Terminal.raw_score
end Profile

end SplitHeat
end Dual
end
end Landau.Sharp
