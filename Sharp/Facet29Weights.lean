module
public import Sharp.Facet29Clock
public import Sharp.ShadowLaw29Rates
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Facet
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open BeamModel (beta)
open Vista (Strip clock damp normFactor)
open Crate (radius)
variable {q : ℕ} {T t δ v j ξ : ℝ}

def alpha (q : ℕ) (T δ : ℝ) :=
  ((q:ℝ)+1-q*δ)*(Sill.hotScale q T δ)^2*beta (q+1)

def gamma (q : ℕ) (T δ : ℝ) :=
  ((q:ℝ)*δ)*(Sill.coldScale q T δ)^2*beta (q+1)

theorem inv_order (hd : 4 ≤ q+1) :
    (q:ℝ)*beta (q+1) = 1 := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (by omega)
  rw [ShadowLaw.beta_eq]
  field_simp

theorem weights (hu : Strip (q+1) T δ v) :
    alpha q T δ ∈ Icc (0:ℝ) (103/100) ∧ gamma q T δ ∈ Icc (0:ℝ) (1/8) := by
  have hj := (Rectangle.small hu.dim).1
  have hs := Rectangle.positive hu.time
  have hp := hu.range.1
  have ht := Arch.clock_pos hu.dim hu.time
  have hz := inv_order hu.dim
  obtain ⟨hn,_,he⟩ := Vista.norm_bounds hu.dim hu.time (Ioc_subset_Icc_self hu.range)
  have hc := short_clock hu.time hu.short (Ioc_subset_Icc_self (Rectangle.small hu.dim))
  have hα : alpha q T δ = (1+beta (q+1)-δ)/normFactor (q+1) δ T ^ 2 := by
    unfold alpha Sill.hotScale
    rw [div_pow,one_pow,mul_one_div,div_mul_eq_mul_div]
    exact congrArg (· / _) (by linear_combination (1-δ)*hz)
  have hγ : gamma q T δ =
      δ/(normFactor (q+1) δ T ^ 2*clock (beta (q+1)) T) := by
    unfold gamma Sill.coldScale
    rw [div_pow,one_pow,mul_pow,Real.sq_sqrt ht.le,mul_one_div,div_mul_eq_mul_div]
    exact congrArg (· / _) (by linear_combination δ*hz)
  rw [hα,hγ]
  refine ⟨⟨div_nonneg (by linarith only [hu.range.2,hu.short,hj]) (by positivity),?_⟩,
    ⟨by positivity,?_⟩⟩
  · rw [div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ hs).mp
    linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg (normFactor (q+1) δ T)),
      he,mul_nonneg hp.le hs.le]
  rw [div_le_iff₀ (by positivity)]
  have hv : v ≤ 1/8 := by linarith only [hu.hi,hs]
  linarith only [mul_le_mul_of_nonneg_left hv
    (show 0 ≤ (1+beta (q+1))*scale T by positivity),he,hu.value]

#print axioms weights

end Facet
end
end Landau.Sharp
