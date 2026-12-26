module
public import Sharp.Scores
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000

theorem logMix_support {d : ℕ} (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (r : ℝ) {s : ℝ} (hs : 0 < s) (x y : Space d) :
    logMix μ r s x + (∑ i, D i (logMix μ r s) x * (y i - x i)) -
      r2 (y-x) / (2*s) ≤ logMix μ r s y := by
  let c := r2 (y-x) / (2*s)
  let L := logMix μ r s y - logMix μ r s x
  let A (v : Space d) := -(r2 (y-r • v)-r2 (x-r • v))/(2*s)
  let k (v : Space d) := kernel r s x v
  have hmx : 0 < mix μ r s x := mix_pos x r μ hs
  have hmy : 0 < mix μ r s y := mix_pos y r μ hs
  have hkx : Mean μ (mix μ r s x) k := by
    exact ⟨integrable_kernel_right x r μ hs, rfl⟩
  have hquad (v : Space d) :
      r2 (y-r • v)-r2 (x-r • v) =
        2 * (∑ i, (x i-r*v i)*(y i-x i)) + r2 (y-x) := by
    unfold r2
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hratio (v : Space d) :
      kernel r s y v = k v * Real.exp (A v) := by
    dsimp [k,kernel,gauss,A]
    rw [mul_assoc,← Real.exp_add]
    congr 2
    ring
  have hky : Mean μ (mix μ r s y) (kernel r s y) :=
    ⟨integrable_kernel_right y r μ hs, rfl⟩
  have hsum := Mean.univ fun i : Fin d => (mean_D_kernel x μ r i hs).scale (y i-x i)
  have ha := (hkx.scale (1-L-c)).add hsum
  have hb := hky.scale (Real.exp (-L))
  have hu := ha.le_of_le hb (by
    intro v
    have hpt := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (A v-L))
      (show 0 ≤ k v from (kernel_pos x v r hs).le)
    rw [sub_eq_add_neg,Real.exp_add] at hpt
    rw [hratio v]
    convert hpt using 1
    · have hf : (∑ i, (y i-x i) * D i (fun z => kernel r s z v) x) =
          (-1/s*k v) * (∑ i, (x i-r*v i)*(y i-x i)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [D_kernel_left]
        dsimp [k]
        ring
      rw [hf]
      unfold A c
      rw [hquad v]
      ring
    · ring)
  have he : Real.exp (-L) * mix μ r s y = mix μ r s x := by
    unfold L logMix
    rw [neg_sub,Real.exp_sub,Real.exp_log hmx,Real.exp_log hmy]
    field_simp
  rw [he] at hu
  have hd : (∑ i, (y i-x i)*D i (mix μ r s) x) =
      mix μ r s x*(∑ i, D i (logMix μ r s) x * (y i-x i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hh := D_exp i x (smooth_logMix μ r hs)
    simp_rw [exp_logMix μ r hs] at hh
    rw [hh]
    ring
  rw [hd] at hu
  apply le_of_mul_le_mul_left _ hmx
  unfold L c at hu
  linarith only [hu]

end
end Landau.Sharp
