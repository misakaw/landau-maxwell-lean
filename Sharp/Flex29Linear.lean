module
public import Sharp.Flex29Wick
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Matrix Filter Topology
open scoped Matrix MatrixOrder ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Flex
variable {d : ℕ}

def linear (u z : Space d) : ℝ := ∑ i, u i * z i

def quadratic (B : Mat d) (z : Space d) : ℝ :=
  ∑ i, ∑ j, B i j * z i * z j

theorem linear_e (i : Fin d) (z : Space d) : linear (e i) z = z i := by
  simp [linear, e]

theorem mean_linear_one (u : Space d) :
    Mean volume 0 (fun z : Space d => linear u z * gauss (d := d) 1 z) := by
  have hs : Mean volume (∑ i : Fin d, u i * 0)
      (fun z : Space d => ∑ i : Fin d, u i * (z i * gauss (d := d) 1 z)) := by
    apply Mean.univ
    intro i
    exact (mean_gauss_coord (d := d) i (by norm_num)).scale (u i)
  have hv : (∑ i : Fin d, u i * 0) = 0 := by simp
  have hf : (fun z : Space d => ∑ i : Fin d, u i * (z i * gauss (d := d) 1 z)) =
      fun z => linear u z * gauss (d := d) 1 z := by
    funext z
    simp only [linear,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  exact (hs.change_value hv).congr (fun z => congrFun hf z)

theorem mean_linear_two (u v : Space d) :
    Mean volume (linear u v)
      (fun z : Space d => linear u z * linear v z * gauss (d := d) 1 z) := by
  have hs : Mean volume
      (∑ i : Fin d, ∑ j : Fin d, u i * v j * (if i = j then 1 else 0))
      (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d,
        u i * v j * (z i * z j * gauss (d := d) 1 z)) := by
    apply Mean.univ
    intro i
    apply Mean.univ
    intro j
    exact (mean_gauss_pair (d := d) i j (by norm_num)).scale (u i * v j)
  have hv : (∑ i : Fin d, ∑ j : Fin d,
      u i * v j * (if i = j then 1 else 0)) = linear u v := by
    simp [linear,mul_ite]
  have hf : (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d,
      u i * v j * (z i * z j * gauss (d := d) 1 z)) =
      fun z => linear u z * linear v z * gauss (d := d) 1 z := by
    funext z
    rw [show linear u z * linear v z = linear v z * linear u z by ring]
    simp only [linear,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  exact (hs.change_value hv).congr (fun z => congrFun hf z)

theorem mean_linear_three (u v w : Space d) :
    Mean volume 0 (fun z : Space d =>
      linear u z * linear v z * linear w z * gauss (d := d) 1 z) := by
  have hs : Mean volume
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, u i * v j * w k * 0)
      (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
        u i * v j * w k * (z i * z j * z k * gauss (d := d) 1 z)) := by
    apply Mean.univ
    intro i
    apply Mean.univ
    intro j
    apply Mean.univ
    intro k
    exact (ScoreMom28.mean_gauss_three (d := d) i j k).scale (u i * v j * w k)
  have hv : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, u i * v j * w k * 0) = 0 := by
    simp
  have hf : (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d,
      u i * v j * w k * (z i * z j * z k * gauss (d := d) 1 z)) =
      fun z => linear u z * linear v z * linear w z * gauss (d := d) 1 z := by
    funext z
    rw [show linear u z * linear v z * linear w z = linear w z * linear v z * linear u z by ring]
    simp only [linear,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  exact (hs.change_value hv).congr (fun z => congrFun hf z)

theorem mean_linear_four (u v w q : Space d) :
    Mean volume
      (linear u v * linear w q + linear u w * linear v q + linear u q * linear v w)
      (fun z : Space d => linear u z * linear v z * linear w z * linear q z *
        gauss (d := d) 1 z) := by
  have hs : Mean volume
      (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        u i * v j * w k * q l *
          ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
           (if i = k then 1 else 0) * (if j = l then 1 else 0) +
           (if i = l then 1 else 0) * (if j = k then 1 else 0)))
      (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        u i * v j * w k * q l * (z i * z j * z k * z l * gauss (d := d) 1 z)) := by
    apply Mean.univ
    intro i
    apply Mean.univ
    intro j
    apply Mean.univ
    intro k
    apply Mean.univ
    intro l
    exact (ScoreMom28.mean_gauss_four (d := d) i j k l).scale (u i * v j * w k * q l)
  have hv : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      u i * v j * w k * q l *
        ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
         (if i = k then 1 else 0) * (if j = l then 1 else 0) +
         (if i = l then 1 else 0) * (if j = k then 1 else 0))) =
      linear u v * linear w q + linear u w * linear v q + linear u q * linear v w := by
    rw [wick (fun i j k l => u i*v j*w k*q l)]
    rw [mul_comm (linear u v) (linear w q),
        mul_comm (linear u w) (linear v q),
        mul_comm (linear u q) (linear v w)]
    simp only [linear,Finset.mul_sum,Finset.sum_mul]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    all_goals
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
  have hf : (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
      u i * v j * w k * q l * (z i * z j * z k * z l * gauss (d := d) 1 z)) =
      fun z => linear u z * linear v z * linear w z * linear q z *
        gauss (d := d) 1 z := by
    funext z
    rw [show linear u z * linear v z * linear w z * linear q z = linear q z * linear w z * linear v z * linear u z by ring]
    simp only [linear,Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  exact (hs.change_value hv).congr (fun z => congrFun hf z)

end Flex
end
end Landau.Sharp
