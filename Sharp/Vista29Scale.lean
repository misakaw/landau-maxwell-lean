module
public import Sharp.Vista29Normalized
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

def normFactor (d : ℕ) (δ t : ℝ) :=
  Real.sqrt (cap d δ t/(clock (beta d) t*damp (1+beta d) t))

def chartUnit (d : ℕ) (δ t : ℝ) :=
  (1-scale t)*normFactor d δ t*clock (beta d) t

def price (d : ℕ) (δ t : ℝ) := scale t/chartUnit d δ t

theorem norm_bounds (hd : 4 ≤ d) (ht : 0 < t) (hδ : δ ∈ Icc 0 (scale t)) :
    0 < normFactor d δ t ∧
    normFactor d δ t ^ 2 * clock (beta d) t = cap d δ t / damp (1+beta d) t ∧
    (1+beta d)*scale t ≤ normFactor d δ t ^ 2 * clock (beta d) t := by
  have hj := small hd
  have hj' := hj.1
  have hs := positive ht
  have hc := hs.trans_le (clock_bounds ht (Ioc_subset_Icc_self hj)).1
  have hu := damp_pos (1+beta d) t
  have hp : 0 < cap d δ t :=
    lt_of_lt_of_le (by positivity) (cap_lower hd ht hδ)
  have he : normFactor d δ t ^ 2 * clock (beta d) t = cap d δ t / damp (1+beta d) t := by
    rw [normFactor,Real.sq_sqrt (by positivity)]
    field_simp
  refine ⟨by unfold normFactor; positivity,he,?_⟩
  rw [he,le_div_iff₀ hu]
  exact cap_lower hd ht hδ

theorem unit_pos (hd : 4 ≤ d) (ht : 0 < t) (hδ : δ ∈ Icc 0 (scale t)) :
    0 < chartUnit d δ t := by
  have hu := remaining t
  have hc := (positive ht).trans_le (clock_bounds ht (Ioc_subset_Icc_self (small hd))).1
  have h := (norm_bounds hd ht hδ).1
  unfold chartUnit
  positivity

theorem normalized_precision (hd : 4 ≤ d) (ht : 0 < t) (hy : scale t ≤ 1/10)
    (hδ : δ ∈ Icc 0 (scale t)) :
    chartUnit d δ t ^ 2 ≤ bandClock d δ t := by
  have h := (norm_bounds hd ht hδ).2.1
  have hu := damp_pos (1+beta d) t
  have hdamp : (1-scale t)^2 = damp (1-beta d) t * damp (1+beta d) t := by
    rw [← damp_one,sq,damp_add,damp_add]
    congr 1
    ring
  refine le_trans (le_of_eq ?_) (frame_precision hd ht hy hδ)
  have he := (eq_div_iff hu.ne').mp h
  rw [chartUnit,mul_pow,mul_pow,hdamp,← he]
  ring

theorem price_bound (hd : 4 ≤ d) (ht : 0 < t) (hδ : δ ∈ Icc 0 (scale t)) :
    0 < price d δ t ∧ (1+beta d)*price d δ t^2 ≤ 1/(1-scale t)^2 := by
  have hs := positive ht
  have he := unit_pos hd ht hδ
  have hu := remaining t
  have hh := (norm_bounds hd ht hδ).2.2
  have hc := (clock_bounds ht (Ioc_subset_Icc_self (small hd))).1
  unfold price
  refine ⟨div_pos hs he,?_⟩
  rw [div_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [one_mul,chartUnit]
  have hp : 0 ≤ normFactor d δ t ^ 2 * clock (beta d) t :=
    mul_nonneg (sq_nonneg _) (hs.le.trans hc)
  linarith only [mul_le_mul_of_nonneg_right
    (mul_le_mul hh hc hs.le hp) (sq_nonneg (1-scale t))]

#print axioms normalized_precision
#print axioms price_bound

end Vista
end
end Landau.Sharp
