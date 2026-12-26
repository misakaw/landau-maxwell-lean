module
public import Sharp.EntropyCoupling
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

/-- A strict violation persists as a lower bound for the cost
of every forward coupling, with a common interval of step sizes. -/
theorem forced_work (hv : MomentFlow ν) (hrs : Rescaling r s) (ht : 0 < t) {K : ℝ}
    (hk : K < along (flowCoeff ν r s) (flowLog ν r s) t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y V : Ω → Space d), MeasurePreserving Y P (law (logMix (ν t) r s)) →
      MeasurePreserving (travel Y V h) P (law (logMix (ν (t+h)) r s)) →
        K < h*speedSq P V/(2*s) - workPair P (logMix (ν t) r s) Y V := by
  have hl := (smoothed_loss_slope hv hrs ht).mono_left (nhdsGT_le_nhdsNE _)
  filter_upwards [hl.eventually (lt_mem_nhds hk),self_mem_nhdsWithin] with h hA hh
  intro Ω m P ins Y V hy hz
  have hp : 0 < h := hh
  apply lt_of_lt_of_le hA
  rw [div_le_iff₀ hp,mul_comm]
  exact travel_loss hv hrs ht.le (by linarith) hy hz

/-- It is enough to construct couplings along arbitrarily small
steps. One may use a different probability space at every step. -/
theorem secant_bound (hv : MomentFlow ν) (hrs : Rescaling r s) (ht : 0 < t) {K : ℝ}
    (hc : ∀ ε : ℝ, 0 < ε → ∃ᶠ h in 𝓝[>] (0:ℝ),
      ∃ (Ω : Type*) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (Y V : Ω → Space d), MeasurePreserving Y P (law (logMix (ν t) r s)) ∧
        MeasurePreserving (travel Y V h) P (law (logMix (ν (t+h)) r s)) ∧
        h*speedSq P V/(2*s) - workPair P (logMix (ν t) r s) Y V ≤ K + ε) :
    along (flowCoeff ν r s) (flowLog ν r s) t ≤ K := by
  by_contra! hn
  obtain ⟨L,hl,hL⟩ := exists_between hn
  obtain ⟨h,⟨Ω,m,P,ins,Y,V,hy,hz,hc'⟩,hu⟩ :=
    ((hc (L-K) (sub_pos.mpr hl)).and_eventually (forced_work hv hrs ht hL)).exists
  have hlt := hu P Y V hy hz
  linarith only [hc',hlt]

end
end Landau.Sharp
