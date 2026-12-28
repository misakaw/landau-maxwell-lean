module
public import Sharp.Pulse28Actual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

variable {T : ℝ} {F G : ℝ → ℂ} {f g c s₀ : ℝ → ℝ}

/-- Recover the complex balance on [0,b] directly from its two real
components. Only the complex generator needs a continuity proof. -/
theorem split_balance (hb : 0 ≤ b) (hg : ContinuousOn G (Icc 0 b))
    (hF : ∀ t, 0 ≤ t → F t = (f t:ℂ)+Complex.I*(g t:ℂ))
    (hG : ∀ t, 0 ≤ t → G t = (c t:ℂ)+Complex.I*(s₀ t:ℂ))
    (hr : f b - f 0 = ∫ t in Icc (0:ℝ) b, c t)
    (hi : g b - g 0 = ∫ t in Icc (0:ℝ) b, s₀ t) :
    F b-F 0 = ∫ t in 0..b, G t := by
  have hI : IntegrableOn G (Icc 0 b) := hg.integrableOn_Icc
  rw [intervalIntegral.integral_of_le hb,← integral_Icc_eq_integral_Ioc,hF _ hb,hF 0 le_rfl]
  apply Complex.ext
  · have he : (∫ t in Icc (0:ℝ) b, G t).re = ∫ t in Icc (0:ℝ) b, c t := by
      exact (integral_re hI).symm.trans (setIntegral_congr_fun measurableSet_Icc fun t ht => by
        change (G t).re = _
        rw [hG t ht.1]
        simp)
    rw [he]
    simpa using hr
  have he : (∫ t in Icc (0:ℝ) b, G t).im = ∫ t in Icc (0:ℝ) b, s₀ t := by
    exact (integral_im hI).symm.trans (setIntegral_congr_fun measurableSet_Icc fun t ht => by
      change (G t).im = _
      rw [hG t ht.1]
      simp)
  rw [he]
  simpa using hi

theorem split_interval (ha : 0 ≤ a) (hab : a ≤ b) (hG : ContinuousOn G (Icc 0 b))
    (hbal : ∀ t, 0 ≤ t → t ≤ b → F t - F 0 = ∫ u in 0..t, G u) :
    F b - F a = ∫ u in a..b, G u := by
  have hi : IntervalIntegrable G volume 0 a := (hG.mono (Icc_subset_Icc le_rfl hab)).intervalIntegrable_of_Icc ha
  have hj : IntervalIntegrable G volume a b := (hG.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc hab
  have hh := intervalIntegral.integral_add_adjacent_intervals hi hj
  rw [← hbal b (ha.trans hab) le_rfl,← hbal a ha hab] at hh
  linear_combination -hh

theorem fix_frequency {E : Type*} [TopologicalSpace E] {S : Set E} {F : ℝ → E → ℂ}
    (h : ContinuousOn (fun p : ℝ × E => F p.1 p.2) (Icc (0:ℝ) T ×ˢ S))
    {k : E} (hk : k ∈ S) :
    ContinuousOn (fun t => F t k) (Icc (0:ℝ) T) := by
  exact h.comp (f:=fun t : ℝ => (t,k)) (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht,hk⟩)

#print axioms split_balance
#print axioms split_interval
#print axioms fix_frequency

end Pulse

end
end Landau.Sharp
