module
public import Sharp.SplitHeat29LineFlux
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

variable {τ σ : ℕ → ℝ} {z : ℝ}

theorem cost_eq (hd : 2 ≤ d) (z : ℝ) :
    factor d * (1/12*(Leading.axial (beta d) z/Axial.n (order d))+
      order d*Leading.p (beta d) z*sideCost (beta d) z) = Leading.cost (beta d) z := by
  have hn := n_pos hd
  have hq := order_pos hd
  have h₁ : beta d*order d = 1 := one_div_mul_cancel hq.ne'
  rw [factor,mul_add,show beta d*Axial.n (order d)/2 *
      (order d * Leading.p (beta d) z * sideCost (beta d) z) =
      Axial.n (order d)/2 * (Leading.p (beta d) z * sideCost (beta d) z) by
    linear_combination (Axial.n (order d)/2 * (Leading.p (beta d) z *
      sideCost (beta d) z)) * h₁]
  rw [sideCost,Leading.cost,n_eq]
  field_simp
  ring

theorem Pair.objective_lim (h : Pair τ σ z) (hd : 2 ≤ d) :
    Tendsto (fun m => objective d (τ m) (σ m)) atTop (𝓝 (Leading.cost (beta d) z)) := by
  have ha := (h.r_lim hd).mul (h.hot_lim hd)
  have hb := ((h.p_lim hd).const_mul (order d)).mul (h.cold_lim hd)
  rw [← cost_eq hd z]
  exact ((ha.add hb).const_mul (factor d)).congr' (Eventually.of_forall fun m =>
    (rescale d (h.pos m) (h.spos m)).symm)

theorem Pair.pay (h : Pair τ σ z) (hd : 2 ≤ d) :
    ∀ᶠ m in atTop, objective d (τ m) (σ m) ≤
      Leading.major (beta d) (σ m/τ m)+factor d/3 := by
  have hp := factor_pos hd
  have he : Leading.cost (beta d) z < Leading.major (beta d) z+factor d/3 :=
    lt_of_le_of_lt (Leading.cost_le (j_pos hd).le h.le) (by linarith)
  have hc := ((Leading.major_cont (beta d)).continuousAt.tendsto.comp h.ratio).add_const
    (factor d/3)
  filter_upwards [(hc.sub (h.objective_lim hd)).eventually
    (lt_mem_nhds (sub_pos.mpr he))] with m hm
  exact (sub_pos.mp hm).le

#print axioms Pair.objective_lim
#print axioms Pair.pay

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
