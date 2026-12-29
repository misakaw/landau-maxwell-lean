module
public import Sharp.Lift29HotSmooth
public import Sharp.SplitHeat29Rows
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

def hotMoment (B : Cloud ι d) (k : Fin d) (t : ℝ) (R : ι → Path d) :=
  ∑ i, B.p i * (R i).W t (fun x => x k)

def paid (B : Cloud ι d) (t : ℝ) (R : ι → Path d) :=
  ∑ i, B.p i * (R i).paid t

def signed (B : Cloud ι d) (k : Fin d) (t : ℝ) (R : ι → Path d)
    (w : ι → Scalar d) :=
  ∑ i, B.p i * (R i).W t (D k (w i))

theorem Finish.coordinate (h : Finish G A B k t C R) (hu : TagLogs B t w)
    (i : ι) (q b : Space d) :
    (R i).W t (D k (Dual.adjusted (w i) q b (center B t i))) =
      q k * (R i).W t (fun x => x k) - (R i).W t (D k (w i)) := by
  have hh (a : ℝ) : (R i).W t (fun _ => a) = 0 := by
    simpa only [mul_one,h.centered i,mul_zero] using
      form_mul ((R i).W t) a (fun _ => 1)
  have he : D k (Dual.adjusted (w i) q b (center B t i)) =
      (fun x => q k*x k + b k * center B t i k) - D k (w i) := by
    funext x
    unfold Dual.adjusted
    rw [D_sub k x (offset_poly _ _).smooth (hu i).1.smooth,offset_D]
    rfl
  rw [he,map_sub,form_add,form_mul,hh,add_zero]

theorem Finish.sum_scores (h : Finish G A B k t C R) (hu : TagLogs B t w) (q b : Space d) :
    (∑ i, B.p i * atScore G A k (R i) t (w i)
      (Dual.adjusted (w i) q b (center B t i))) =
    (∑ i, B.p i * Dual.terminal (G.matrix A k t) (A.p t) (A.u t) (w i)
      (Dual.adjusted (w i) q b (center B t i))) - 2*q k*hotMoment B k t R +
        2*signed B k t R w + paid B t R := by
  unfold hotMoment paid signed
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [atScore,h.coordinate hu]
  ring

theorem Finish.rows (h : Finish G A B k t C R) (hu : TagLogs B t w)
    (M q b : Space d) :
    (∑ j, B.p j * Dual.terminal M (A.p t) (A.u t) (w j)
      (Dual.adjusted (w j) q b (center B t j))) =
      balance M (A.p t) q b (tagInfo B w)
        (pool B.p (fun j => Velocity.diagonal (tagFlow B j t))) (meanSq B.start t) (A.u t)
      - 2*A.u t * ∑ j, B.p j * Dual.gain M (w j) := by
  have hz (j : ι) : B.p j * Dual.terminal M (A.p t) (A.u t) (w j)
      (Dual.adjusted (w j) q b (center B t j)) = B.p j *
        (∑ i, rowValue (A.p t i) (A.u t) (M i) ((1/order d)*others q i-2*q i)
          (q i) (b i) (info (w j) i) (Velocity.diagonal (tagFlow B j t) i)
            ((center B t j i)^2)) - 2*A.u t * (B.p j * Dual.gain M (w j)) := by
    have hy := CommonLinear.prescribed_law h.dim h.standard (dirac_second (B.z j)) zero_lt_one
    have hx : IsProbabilityMeasure (tagFlow B j t) := hy.prob _ h.positive.le
    have : IsProbabilityMeasure (law (w j)) := (hu j).2 ▸ hx
    have hp : Tails (law (w j)) := (hu j).2 ▸ h.rich.tail (B.z j) t h.positive
    have hm := center_mean h.dim h.standard h.positive.le j
    rw [(hu j).2] at hm
    rw [(hu j).2,hp.terminal_adjusted h.dim (hu j).1 _ _ q b _ hm,mul_sub,
      mul_left_comm (B.p j) (2*A.u t)]
  simp only [hz,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [balance_pool B.total M (A.p t) q b (fun j => info (w j))
    (fun j => Velocity.diagonal (tagFlow B j t)) (fun j i => (center B t j i)^2),center_pool]
  rfl

#print axioms Finish.sum_scores
#print axioms Finish.rows

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
