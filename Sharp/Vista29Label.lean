module
public import Sharp.Vista29Mix
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle Dual.SplitHeat.BeamModel Landau.Dynamics Landau.Velocity.Walk
variable {t j a b δ : ℝ}
open Dual.SplitHeat
variable {w P B y v f : ℝ}
variable {r L A D W : ℝ}

theorem factor_nonneg (hj : j ∈ Ioc (0:ℝ) (1/3)) : 0 ≤ factor j := by
  have h : 0 ≤ 1-j := by linarith only [hj.2]
  unfold factor
  positivity

theorem bridge (hj : j ∈ Ioc (0:ℝ) (1/3)) (ht : 0 < t)
    (hr : 0 ≤ r) (hL : 1 ≤ L) (hrb : j*(1+j)*r ≤ b)
    (hB : B ≤ r*(1-(rho j t)^2))
    (hg : A ≤ L*r*(1-(rho j t)^2)+(rho j t)^2*r^2*deviation j t)
    (hh : A ≤ L^2/(2*j))
    (hW : W ≤ (j/L)^2*(A/9+4*L/45*B)) :
    W ≤ (j*b/(1+j)) * (scale t/(1-scale t)*factor j) := by
  have hj₀ := hj.1
  have hs := positive ht
  have hu := remaining t
  have hL₀ : 0 < L := by linarith only [hL]
  have hf := factor_nonneg hj
  have ho := orientation ⟨hj₀,by linarith only [hj.2]⟩ ht hr hL₀.le hB hg hh
  refine (hW.trans (mul_le_mul_of_nonneg_left ho (sq_nonneg (j/L)))).trans ?_
  have hk : j^2*r/L ≤ j*b/(1+j) := by
    refine (div_le_self (by positivity) hL).trans ?_
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hrb hj₀.le]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hk (by positivity))
  field_simp

theorem projected (hj : j ∈ Ioc (0:ℝ) (1/3)) (hy : y ∈ Icc (0:ℝ) (1/10))
    (hf : (1+j)*f^2 ≤ 1/(1-y)^2)
    (hb : 0 ≤ b) (hv : 0 ≤ v) (hL : 1 ≤ L)
    (hW : W ≤ (j*b/(1+j)) * (y/(1-y)*factor j))
    (hD : D^2 ≤ 10/3*W)
    (ha : a^2 ≤ f^2*(v*b/L)*D^2) :
    a ≤ lead j v y*(b/(1+j)) := by
  have hj₀ := hj.1
  have hs := hy.1
  have hu : 0 < 1-y := by linarith only [hy.2]
  have hL₀ : 0 < L := by linarith only [hL]
  have hf' : f^2 ≤ 1/(1-y)^2/(1+j) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact hf
  apply le_of_sq_le_sq _ (by unfold lead; positivity)
  rw [mul_pow,lead_sq (Ioc_subset_Icc_self hj) hv hy]
  have hp := mul_le_mul hf' (div_le_self (show 0 ≤ v*b by positivity) hL)
    (by positivity) (by positivity)
  refine (ha.trans (mul_le_mul hp (hD.trans (mul_le_mul_of_nonneg_left hW
    (by norm_num))) (sq_nonneg D) (by positivity))).trans (le_of_eq ?_)
  field_simp

#print axioms bridge
#print axioms projected

end Vista
end
end Landau.Sharp
