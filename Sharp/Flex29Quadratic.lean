module
public import Sharp.Flex29Linear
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

def standardScoreQuad (m : Space d) (B : Mat d) (z : Space d) : ℝ :=
  linear m z + (quadratic B z - Matrix.trace B) / 2

theorem mean_standardScoreQuad_sq (m : Space d) (B : Mat d)
    (hB : Bᵀ = B) :
    Mean volume (linear m m + Matrix.trace (B * B) / 2)
      (fun z : Space d => standardScoreQuad m B z ^ 2 * gauss (d := d) 1 z) := by
  have hbsym : ∀ i j : Fin d, B i j = B j i := by
    intro i j
    have h := congrArg (fun M : Mat d => M i j) hB
    simpa using h.symm
  let qbar := Matrix.trace B
  let A : Space d → ℝ := fun z => linear m z
  let Q : Space d → ℝ := fun z => quadratic B z
  have hA : Mean volume 0 (fun z : Space d => A z * gauss (d := d) 1 z) := by
    simpa [A] using mean_linear_one m
  have hA2 : Mean volume (linear m m)
      (fun z : Space d => A z ^ 2 * gauss (d := d) 1 z) := by
    have h := mean_linear_two m m
    exact h.congr (fun z => by dsimp [A]; rw [pow_two])
  have hAQ : Mean volume 0
      (fun z : Space d => A z * Q z * gauss (d := d) 1 z) := by
    have hs : Mean volume
        (∑ i : Fin d, ∑ j : Fin d, B i j * 0)
        (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d,
          B i j * (linear m z * z i * z j * gauss (d := d) 1 z)) := by
      apply Mean.univ
      intro i
      apply Mean.univ
      intro j
      simpa only [linear_e] using (mean_linear_three m (e i) (e j)).scale (B i j)
    have hv : (∑ i : Fin d, ∑ j : Fin d, B i j * 0) = 0 := by simp
    have hf : (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d,
        B i j * (linear m z * z i * z j * gauss (d := d) 1 z)) =
        fun z => A z * Q z * gauss (d := d) 1 z := by
      funext z
      simp only [A,Q,quadratic,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    exact (hs.change_value hv).congr (fun z => congrFun hf z)
  have hAcenter : Mean volume 0
      (fun z : Space d => A z * (Q z - qbar) * gauss (d := d) 1 z) := by
    have h := hAQ.sub (hA.scale qbar)
    exact (h.change_value (by simp)).congr (fun z => by simp [A]; ring)
  have hQ : Mean volume qbar (fun z : Space d => Q z * gauss (d := d) 1 z) := by
    have hs : Mean volume
        (∑ i : Fin d, ∑ j : Fin d, B i j * (if i = j then 1 else 0))
        (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d,
          B i j * (z i * z j * gauss (d := d) 1 z)) := by
      apply Mean.univ
      intro i
      apply Mean.univ
      intro j
      exact (mean_gauss_pair (d := d) i j (by norm_num)).scale (B i j)
    have hv : (∑ i : Fin d, ∑ j : Fin d,
        B i j * (if i = j then 1 else 0)) = qbar := by
      simp [qbar, Matrix.trace, mul_ite]
    have hf : (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d,
        B i j * (z i * z j * gauss (d := d) 1 z)) =
        fun z => Q z * gauss (d := d) 1 z := by
      funext z
      simp only [Q,quadratic,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    exact (hs.change_value hv).congr (fun z => congrFun hf z)
  have hQ2 : Mean volume (qbar ^ 2 + 2 * Matrix.trace (B * B))
      (fun z : Space d => Q z ^ 2 * gauss (d := d) 1 z) := by
    have hs : Mean volume
        (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          B i j * B k l *
            ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
             (if i = k then 1 else 0) * (if j = l then 1 else 0) +
             (if i = l then 1 else 0) * (if j = k then 1 else 0)))
        (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
          B i j * B k l * (z i * z j * z k * z l * gauss (d := d) 1 z)) := by
      apply Mean.univ
      intro i
      apply Mean.univ
      intro j
      apply Mean.univ
      intro k
      apply Mean.univ
      intro l
      exact (ScoreMom28.mean_gauss_four (d := d) i j k l).scale (B i j * B k l)
    have hv : (∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        B i j * B k l *
          ((if i = j then 1 else 0) * (if k = l then 1 else 0) +
           (if i = k then 1 else 0) * (if j = l then 1 else 0) +
           (if i = l then 1 else 0) * (if j = k then 1 else 0))) =
        qbar ^ 2 + 2 * Matrix.trace (B * B) := by
      rw [wick (fun i j k l => B i j*B k l)]
      have he : (∑ i,∑ j, B i j * B i j) = Matrix.trace (B*B) := by
        simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact congrArg (B i j * ·) (hbsym i j)
      have hq : (∑ i,∑ j, B i i*B j j) = qbar^2 := by
        simp only [qbar,Matrix.trace,Matrix.diag_apply,pow_two,Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_comm
      rw [he,hq,show (∑ i,∑ j, B i j * B j i) = Matrix.trace (B*B) from rfl]
      ring
    have hf : (fun z : Space d => ∑ i : Fin d, ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d,
        B i j * B k l * (z i * z j * z k * z l * gauss (d := d) 1 z)) =
        fun z => Q z ^ 2 * gauss (d := d) 1 z := by
      funext z
      simp only [Q,quadratic,pow_two,Finset.mul_sum,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    exact (hs.change_value hv).congr (fun z => congrFun hf z)
  have hQcenter2 : Mean volume (2 * Matrix.trace (B * B))
      (fun z : Space d => (Q z - qbar) ^ 2 * gauss (d := d) 1 z) := by
    have hconst := (mean_gauss d (by norm_num : (0:ℝ) < 1)).scale (qbar ^ 2)
    have h := (hQ2.sub (hQ.scale (2 * qbar))).add hconst
    exact (h.change_value (by ring)).congr (fun z => by ring)
  have hfinal := (hA2.add hAcenter).add (hQcenter2.scale (1/4))
  have hv : linear m m + 0 + (1/4) * (2 * Matrix.trace (B * B)) =
      linear m m + Matrix.trace (B * B) / 2 := by ring
  refine (hfinal.change_value hv).congr (fun z => ?_)
  simp [standardScoreQuad, A, Q]
  ring

end Flex
end
end Landau.Sharp
