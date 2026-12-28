module
public import Sharp.SmallCritical28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


open Landau.Dynamics
variable {C θ : ℝ}

def price (d : ℕ) (θ : ℝ) := -((d:ℝ)+1)/2 * Real.log θ

def excess (ν : Curve d) (θ t : ℝ) :=
  entropyAt ν (θ*t) - entropyAt ν t - price d θ

theorem choose_fraction (hC : (d:ℝ)+1 < C) :
    ∃ θ ∈ Ioo (0:ℝ) 1, price d θ < (1-θ)*C/2 := by
  have hp : 0 < C := by linarith only [hC,Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨θ,ha,hb⟩ := exists_between ((div_lt_one hp).mpr hC)
  have hθ : 0 < θ := lt_trans (by positivity) ha
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hθ)
  rw [Real.log_inv] at hl
  have hx : θ⁻¹-1 = (1-θ)/θ := by field_simp
  rw [hx] at hl
  refine ⟨θ,⟨hθ,hb⟩,?_⟩
  have hc := (div_lt_iff₀ hp).mp ha
  have hf : ((d:ℝ)+1)*((1-θ)/θ) < (1-θ)*C := by
    rw [← mul_div_assoc,div_lt_iff₀ hθ]
    linarith only [mul_lt_mul_of_pos_left hc (sub_pos.mpr hb)]
  unfold price
  linarith only [hf,mul_le_mul_of_nonneg_left hl (show 0 ≤ (d:ℝ)+1 by positivity)]

theorem budget_drop (hv : MomentFlow ν) (ha : 0 < a) (hab : a < b) :
    (b-a)*dissipationAt ν b ≤ entropyAt ν a - entropyAt ν b := by
  have hw := hv.toNormalizedWeak.toWeak
  have hn := (hv.normal 0 le_rfl).normalized
  have hm := (hw.production_antitone (static_estimate hv.dim) hn).mono
    (show Icc a b ⊆ Ioi 0 from fun _ h => ha.trans_le h.1)
  have hi : IntegrableOn (dissipationAt ν) (Icc a b) := hm.integrableOn_isCompact isCompact_Icc
  have hc : IntegrableOn (fun _ => dissipationAt ν b) (Icc a b) :=
    continuousOn_const.integrableOn_Icc
  have hconst : (∫ _ in Icc a b, dissipationAt ν b) = (b-a)*dissipationAt ν b := by
    rw [setIntegral_const,Real.volume_real_Icc_of_le hab.le,smul_eq_mul]
  rw [hw.entropy_balance (static_estimate hv.dim) hn ha hab,← hconst]
  exact setIntegral_mono_on hc hi measurableSet_Icc
    (fun x hx => hm hx (right_mem_Icc.mpr hab.le) hx.2)

theorem excess_of_scaled (hv : MomentFlow ν) (ht : 0 < t) (hθ : θ ∈ Ioo (0:ℝ) 1)
    (h : C < ScaledD ν t) :
    ((1-θ)*C)/((Real.exp (2*t)-1)/t) - price d θ < excess ν θ t := by
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*t))
  have hn : 0 < 1-θ := sub_pos.mpr hθ.2
  have hh := mul_lt_mul_of_pos_left h hn
  unfold ScaledD at hh
  have hpos : 0 < θ*t := mul_pos hθ.1 ht
  have hb : θ*t < t := (mul_lt_of_lt_one_left ht hθ.2)
  refine sub_lt_sub_right (lt_of_lt_of_le ?_ (budget_drop hv hpos hb)) _
  rw [div_lt_iff₀ (div_pos he ht),← mul_div_assoc,lt_div_iff₀ ht]
  linarith only [mul_lt_mul_of_pos_right hh ht]

theorem drop_of_witness [NeZero d] {E : Experiment d} {τ : ℕ → ℝ}
    {ρ : ℕ → Measure (Space d)} {c : ℝ} (hd : 2 ≤ d) (hC : (d:ℝ)+1 < C)
    (w : Small.Witness E j C c τ ρ) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∃ ε : ℝ, 0 < ε ∧
      ∀ᶠ n in atTop, ε < excess (E.pathLaw (ρ n)) θ (τ n) := by
  obtain ⟨θ,hθ,hb⟩ := choose_fraction hC
  obtain ⟨ε,hε,he⟩ := exists_between (sub_pos.mpr hb)
  have hl := (tendsto_const_nhds (x := (1-θ)*C) |>.div
    (Small.scale_slope.comp w.times) (by norm_num : (2:ℝ) ≠ 0)).sub_const (price d θ)
  refine ⟨θ,hθ,ε,hε,?_⟩
  filter_upwards [hl.eventually (lt_mem_nhds he)] with n hn
  have := (w.standard n).prob
  exact lt_trans hn (excess_of_scaled (E.velocity_solution (w.standard n) hd).1
    (w.positive n) hθ (w.excess n))

#print axioms drop_of_witness

end Moving

end
end Landau.Sharp
