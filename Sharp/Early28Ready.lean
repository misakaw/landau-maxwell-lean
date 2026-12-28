module
public import Sharp.Early28Uniform
public import Sharp.Early28Slope
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

variable {ρ : ℕ → Measure (Space 3)} {τ σ : ℕ → ℝ}

structure Certificate (μ₀ : Measure (Space 3)) (k : Fin 3) (t : ℝ) : Prop where
  short : t ≤ 1/100
  narrow : diffusivity μ₀ k ≤ 1/100
  relative : diffusivity μ₀ k ≤ scale t
  pointwise : ∀ s ∈ Ioc 0 t, Fits k t s (due μ₀ k s)
  cost : left μ₀ k t ≤ 2*targetCap t

theorem affordable (h : Narrow ρ k τ) (v : Slopes ρ k τ τ 1) :
    ∀ᶠ n in atTop, left (ρ n) k (τ n) ≤ 2*targetCap (τ n) := by
  obtain ⟨i,j,hi,hj,he⟩ := pair k
  filter_upwards [(h.ordinary_limit v hi hj).eventually
    (gt_mem_nhds (by norm_num : (-7:ℝ)/300 < 0)),
    h.singular_limit.eventually (gt_mem_nhds (by norm_num : (-421:ℝ)/24000 < 0))] with n hr hs
  have ha := price_compare (h.standard n) (h.pos n) hi hj he
  have hg := div_nonneg ((h.standard n).diffusivity_nonneg h3 k) (h.pos n).le
  have h₁ := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hr) (h.pos n).le
  have h₂ := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hs) hg
  linarith only [ha,h₁,h₂]

theorem certified (H : Expansion) (h : Narrow ρ k τ) :
    ∀ᶠ n in atTop, Certificate (ρ n) k (τ n) := by
  have hx := h.thin.eventually_lt (scaleSlope.comp h.time) (by norm_num)
  have he : (0:ℝ) < 1/100 := by norm_num
  filter_upwards [hx,h.coef.eventually (gt_mem_nhds he),
    (Small.zero_time h.time).eventually (gt_mem_nhds he),simultaneous H h,
    affordable h (H _ _ _ h _ _ h.last)] with n hn hδ ht hu hp
  exact ⟨le_of_lt ht,le_of_lt hδ,
    ((div_lt_div_iff_of_pos_right (h.pos n)).mp hn).le,hu,hp⟩

#print axioms certified

end Early

end Dual

end
end Landau.Sharp
