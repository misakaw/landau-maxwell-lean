module
public import Sharp.AlignTranslate28
public import Sharp.AlignSecond28
public import Sharp.AlignTail28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Align

open Landau.Dynamics Landau.Velocity.Atom

variable {P : Space d ≃L[ℝ] Space d} {j : Fin d} {x y w : Space d} {c z u v : ℝ}

variable {K δ η : ℝ}

theorem high_diffusivity (d : ℕ) (h K : ℝ) (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, B ≤ r → price d (h^2*(K+1)/r) < η := by
  have hl : Tendsto (fun r : ℝ => h^2*(K+1)/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hp : Tendsto (fun r : ℝ => price d (h^2*(K+1)/r)) atTop (𝓝 0) := by
    simpa only [price,zero_div,Real.sqrt_zero,mul_zero,add_zero] using
      (hl.div_const 2).add (hl.sqrt.const_mul (d:ℝ))
  obtain ⟨B,hB⟩ := eventually_atTop.1 (hp.eventually (gt_mem_nhds hη))
  exact ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),
    fun r hr => hB r ((le_max_left _ _).trans hr)⟩

variable [NeZero d] (E : Experiment d)

/-- Large diffusivity ratio controls every displacement after
a deterministic translation, without any restriction on the base point. -/
theorem wide_cost (hd : 2 ≤ d) (ht : 0 < t) (ht' : t ≤ 1/2)
    (hm : MinDiffusion μ δ) (hδ : 0 < δ) (hk : 0 ≤ K)
    (hm₆ : Shift.moment6 E.P (Shift.disturbance E μ t w) ≤ K*t^3)
    (hb : ∃ B, ∀ᵐ p ∂E.P, r2 (Shift.disturbance E μ t w p) ≤ B)
    (x : Space d) (h : ℝ) :
    (∫ p, r2 (point E μ t (x+(Real.sqrt t*h) • w) p -
       (point E μ t x p+(Real.sqrt t*h) • w)) ∂E.P) / bandClock d δ t ≤
      h^2*(K+1)/(δ/t) := by
  obtain ⟨B,hB⟩ := hb
  rw [location_cost]
  refine (div_le_div₀ (by positivity : 0 ≤ (Real.sqrt t*h)^2 * ((K+1)*t)) (mul_le_mul_of_nonneg_left
    (response_second ht (Shift.disturbance_meas E μ t w) hm₆ hB) (sq_nonneg _))
    (by positivity : 0 < t*δ) (wide_clock hd ht ht' hm)).trans_eq ?_
  rw [mul_pow,Real.sq_sqrt ht.le]
  field_simp

#print axioms wide_cost
#print axioms high_diffusivity

end Align

end
end Landau.Sharp
