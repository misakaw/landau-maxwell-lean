module
public import Sharp.TriMoment28WidthFlow
public import Sharp.TriMoment28Ready
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation
open scoped Matrix
open Estimates (velocity)
variable {s : ℝ} {N : ℕ}

theorem width_id (hs : s ∈ Ioc (0:ℝ) (77/1521)) : Estimates.width (root s) = s :=
  width_root (by linarith only [hs.2])

theorem width_near (hs : s ∈ Ioc (0:ℝ) (77/1521)) :
    ∀ᶠ r in 𝓝 s, Estimates.width (root r) = r := by
  filter_upwards [gt_mem_nhds (show s < 1 by linarith only [hs.2])] with r hr
  exact width_root hr.le

theorem inverse_speed (hs : 0 < s) (i : Fin 3) :
    HasDerivAt (fun r => (factorAt r i)⁻¹) (-logRate s i*(factorAt s i)⁻¹) s := by
  have h := hasDerivAt_id' s
  have hh := Real.sqrt_pos.mpr hs
  by_cases hi : i = 0
  · simp only [factorAt,logRate,hi,ite_true]
    apply (h.inv hs.ne').congr_deriv
    ring
  simp only [factorAt,logRate,hi,ite_false]
  apply ((h.sqrt hs.ne').inv hh.ne').congr_deriv
  rw [Real.sq_sqrt hs.le]
  field_simp

theorem factor_speed (hs : s ∈ Ioc (0:ℝ) (77/1521)) (i : Fin 3) :
    HasDerivAt (fun r => (factorAt (Estimates.width (root r)) i)⁻¹)
      (-logRate s i*(factorAt s i)⁻¹) s := by
  apply (inverse_speed hs.1 i).congr_of_eventuallyEq
  filter_upwards [width_near hs] with r hr
  rw [hr]

theorem speed_reduced (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (σ : Pattern N) (i j : Fin 3) :
    HasDerivAt (fun r => reduced (root r) N σ i j)
      (gamma (root s) N σ i j +
        (chartDrift i+chartDrift j) * reduced (root s) N σ i j) s := by
  have hh := ((factor_speed hs i).mul (width_speed_cov hs hn σ i j)).mul (factor_speed hs j)
  simp only [reduced,rescale_apply]
  apply hh.congr_deriv
  simp only [gamma,corrected,rescale_apply,rawVelocity,Matrix.of_apply,Pi.mul_apply,logCorr,width_id hs]
  ring

theorem expand_entry (s : ℝ) (V : TriGauss.Point) (i : Fin 3) :
    (scaleInv s *ᵥ V) i = (factorAt s i)⁻¹ * V i :=
  Matrix.mulVec_diagonal _ _ _

theorem speed_axial (hs : s ∈ Ioc (0:ℝ) (77/1521)) (i : Fin 3) :
    HasDerivAt (fun r => axial ((root r)^4) i) (-axial (velocity (root s)) i / velocity (root s)) s := by
  have hp := velocity_pos hs
  fin_cases i
  · have hh : HasDerivAt (fun r => 1-r) (-1) s := by
      simpa using (hasDerivAt_id' s).const_sub 1
    change HasDerivAt (fun r => (root r)^4) (-velocity (root s) / velocity (root s)) s
    rw [neg_div,div_self hp.ne']
    apply hh.congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds (show s < 1 by linarith only [hs.2])] with r hr
    exact root_pow hr.le
  · simpa [axial] using (hasDerivAt_const s (0:ℝ))
  · simpa [axial] using (hasDerivAt_const s (0:ℝ))

def axialMean (q : ℝ) (N : ℕ) (σ : Pattern N) := hotMean q (col q N σ 0)

theorem speed_hot (hs : s ∈ Ioc (0:ℝ) (77/1521)) (hn : 0 < N)
    (σ : Pattern N) (i : Fin 3) :
    HasDerivAt (fun r => axialMean (root r) N σ i)
      (rate0 (root s) N σ i + chartDrift i * axialMean (root s) N σ i) s := by
  have hh := (factor_speed hs i).mul
    ((width_speed_col hs hn σ (show 0 < 3 by decide) i).sub (speed_axial hs i))
  simp only [axialMean,hotMean,expand_entry,Pi.sub_apply]
  apply hh.congr_deriv
  simp only [rate0,hotRate,expand_entry,rawAxial,Pi.sub_apply,logCorr,width_id hs]
  ring

end Rotation

#print axioms Rotation.speed_reduced
#print axioms Rotation.speed_hot

end
end Landau.Sharp.TriMoment
