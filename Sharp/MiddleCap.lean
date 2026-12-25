module
public import Sharp.MiddleSlice
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

/-- An enlarged all-time range in every dimension, obtained by retaining
the sign of the directional source before applying the quadratic bound. -/
theorem middle_cap (hv : MomentFlow ν) (ht : 0 < t)
    (hT : ∀ i, diagonal (ν 0) i ≤ middleTemp d) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hd := hv.dim
  have hq := order_pos hd
  have hm (i : Fin d) : 1-middleWidth d ≤ diffusivity (ν 0) i := by
    rw [diffusivity,le_div_iff₀ hq]
    have h₁ := hT i
    unfold middleTemp at h₁
    have he : order d = (d:ℝ)-1 := rfl
    linarith only [he,h₁]
  refine cap_of_smoothed hv ht (by positivity) fun n => ?_
  let M := flowCoeff ν (regR n) (regS n)
  let U := flowLog ν (regR n) (regS n)
  let C := (d:ℝ)+1
  have hf := hv.smoothed (b := t) (rescaling_reg n) (le_refl 0)
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).mpr
    (hf.rate_integrable ht.le)
  have hw : scaledGap C (along M U) t ≤ scaledGap C (along M U) 0 := by
    apply integrated_scaled ht.le (along M U) (rate M U) hi (fun x hx => hf.balance hx)
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [hf.regular_ae ht.le,ae_restrict_mem measurableSet_Icc] with x hreg hx
    have := hf.probability x hx
    exact middle_slice hv hx.1 (rescaling_reg n) hm hreg
  have hzero : scaledGap C (along M U) 0 = 0 := by simp [scaledGap,scale]
  rw [hzero,scaledGap] at hw
  have hle := nonpos_of_mul_nonpos_right hw (scale_range ht).1
  have he : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  rw [decayCap,le_div_iff₀ he,mul_comm]
  exact sub_nonpos.mp hle



def Window (μ : Measure (Space d)) (t : ℝ) : Prop :=
  GapRegion μ t ∧ ∃ i, middleTemp d < diagonal μ i

theorem window_iff [NeZero d] (hd : 2 ≤ d) (E : Experiment d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔
      ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
        ∀ t, Window ρ t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1 := by
  rw [gap_iff hd E]
  constructor
  · exact fun h ρ hs hb τ ht => h ρ hs hb τ ht.1
  intro ρcap ρ hs hb τ ht
  by_cases hx : ∃ i, middleTemp d < diagonal ρ i
  · exact ρcap ρ hs hb τ ⟨ht,hx⟩
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  apply middle_cap hv ht.1.1
  rw [he]
  push Not at hx
  exact hx

#print axioms middle_cap
#print axioms window_iff

end
end Landau.Sharp
