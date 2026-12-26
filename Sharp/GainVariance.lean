module
public import Sharp.BrownianPsi
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem gain_variance {q : ℕ} (z : Space q) :
    Integrable (fun w => gauss 2 w * spectralVariance q
      (r2 (w + (2:ℝ) • z)) (r2 w)) ∧
    (∫ w, gauss 2 w * spectralVariance q
      (r2 (w + (2:ℝ) • z)) (r2 w)) = (q:ℝ) + r2 z := by
  have hG : Mean volume 1 (gauss (d := q) 2) := mean_gauss q (by norm_num)
  have hpair (i : Fin q) : Mean volume 2 (fun w : Space q => w i ^ 2 * gauss 2 w) := by
    have h := mean_gauss_pair (d := q) i i (by norm_num : (0:ℝ) < 2)
    simpa using h.congr (fun w => by simp [pow_two])
  have hcoord (i : Fin q) : Mean volume 0 (fun w : Space q => w i * gauss 2 w) :=
    mean_gauss_coord (d := q) i (by norm_num)
  have hbase : Mean volume (2 * (q:ℝ))
      (fun w : Space q => gauss 2 w * r2 w) := by
    have hs := Mean.univ fun i : Fin q => hpair i
    refine (hs.change_value ?_).congr fun w => ?_
    · simp [Finset.sum_const]
      ring
    · simp only [r2, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
  have hshiftEach (i : Fin q) :
      Mean volume (2 + 4 * (z i)^2)
        (fun w : Space q => gauss 2 w * (w i + 2 * z i)^2) := by
    have hci := (hcoord i).scale (4 * z i)
    have hgi := hG.scale (4 * (z i)^2)
    have hs := ((hpair i).add hci).add hgi
    refine (hs.change_value ?_).congr fun w => ?_
    · ring
    ·
      ring
  have hshift : Mean volume (2 * (q:ℝ) + 4 * r2 z)
      (fun w : Space q => gauss 2 w * r2 (w + (2:ℝ) • z)) := by
    have hs := Mean.univ fun i : Fin q => hshiftEach i
    refine (hs.change_value ?_).congr fun w => ?_
    · simp [Finset.sum_add_distrib, Finset.sum_const, r2]
      rw [Finset.mul_sum]
      ring
    · simp [r2, Finset.mul_sum, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hbscale : (∑' n, bridgeScale n) = (1/3:ℝ) := scale_sum.tsum_eq
  have hoscale : (∑' n, oddScales n) = (1/4:ℝ) := odd_scale_sum.tsum_eq
  have hescale : (∑' n, evenScales n) = (1/12:ℝ) := even_scale_sum.tsum_eq
  have hresult := ((hG.scale ((q:ℝ) / 3)).add
    ((hshift.scale (1/4)).add (hbase.scale (1/12))))
  have hmean : Mean volume ((q:ℝ) + r2 z)
      (fun w : Space q => gauss 2 w * spectralVariance q
        (r2 (w + (2:ℝ) • z)) (r2 w)) := by
    refine (hresult.change_value ?_).congr fun w => ?_
    · ring
    ·
      unfold spectralVariance
      rw [hbscale, hoscale, hescale]
      ring
  exact ⟨hmean.integrable, hmean.value⟩

end
end Landau.Sharp
