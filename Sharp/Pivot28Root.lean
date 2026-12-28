module
public import Sharp.Pivot28Pair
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

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

variable {σ l : ℝ}

theorem root_bound (hσ : 0 < σ) (hl : 0 ≤ l) :
    σ*scoreRoot σ l ≤
      Real.sqrt ((17/10+8*l/5+l^2)*σ*(σ*l)+5/4*l*(σ*l)) := by
  have he := energy_nonneg hσ hl
  apply Real.le_sqrt_of_sq_le
  rw [scoreRoot,mul_pow,Real.sq_sqrt (by positivity)]
  unfold energy
  have hx : σ^2*l*(l/σ) = σ*l^2 := by field_simp
  linarith only [hx,show 0 ≤ σ^2*l by positivity,show 0 ≤ σ^2*l^2 by positivity,
    show 0 ≤ σ^2*l^3 by positivity,show 0 ≤ σ*l^2 by positivity]

def hotBudget (t σ l : ℝ) :=
  (Real.sqrt l/8+scoreRoot σ l)*σ+t*l

theorem combined (h : Window t σ l) :
    hotBudget t σ l + 47/100*σ*Real.sqrt l + 5/2*t*l + σ*l*Real.sqrt l ≤
      envelope σ (σ*l) l := by
  have hp := h.pos
  have hl := h.low
  have hh : Real.sqrt (σ*(σ*l)) = σ*Real.sqrt l := by
    rw [← mul_assoc,← sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hp.le]
  unfold hotBudget envelope
  rw [hh]
  linarith only [root_bound hp hl,mul_le_mul_of_nonneg_right h.ratio hl,
    show 0 ≤ σ*l by positivity,show 0 ≤ σ*Real.sqrt l by positivity]

#print axioms root_bound
#print axioms combined

end Prompt.Pivot

end Dual

end
end Landau.Sharp
