module
public import Sharp.LogSupport
public import Sharp.EntropyRatio
public import Sharp.EntropyMeans
public import Sharp.SpeedLimit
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

/-- This estimate applies to every coupling of the two smoothed
marginals. It requires neither a time derivative of the coupling
nor a common sample space at different step sizes. -/
theorem entropy_coupling (hv : MomentFlow ν) (hrs : Rescaling r s)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : MeasurePreserving Y P (law (logMix (ν a) r s)))
    (hz : MeasurePreserving Z P (law (logMix (ν b) r s))) :
    entropyValue ν r s a - entropyValue ν r s b ≤
      (∑ i, ∫ ω, (Z ω i - Y ω i)^2 ∂P)/(2*s) -
        ∑ i, ∫ ω, D i (logMix (ν a) r s) (Y ω) * (Z ω i - Y ω i) ∂P := by
  have := (hv.normal a ha).prob
  have := (hv.normal b hb).prob
  have hs := hrs.2.1
  have hd (i : Fin d) : MemLp (fun ω => Z ω i - Y ω i) 2 P :=
    (((hv.prepared r hs hb).velocity i).comp_measurePreserving hz).sub
      (((hv.prepared r hs ha).velocity i).comp_measurePreserving hy)
  have hk (i : Fin d) : Mean P (∫ ω, (Z ω i - Y ω i)^2 ∂P)
      (fun ω => (Z ω i - Y ω i)^2) := ⟨(hd i).integrable_sq,rfl⟩
  have he (i : Fin d) : Mean P
      (∫ ω, D i (logMix (ν a) r s) (Y ω) * (Z ω i - Y ω i) ∂P)
      (fun ω => D i (logMix (ν a) r s) (Y ω) * (Z ω i - Y ω i)) :=
    ⟨((score_mem hv hrs ha i).comp_measurePreserving hy).integrable_mul (hd i),rfl⟩
  have hl := ((entropy_mean hv hrs ha).preserving hy).sub ((entropy_mean hv hrs hb).preserving hz)
  have hr := (((Mean.univ hk).div (2*s)).sub (Mean.univ he)).add
    (((entropy_ratio (ν a) (ν b) r hs).preserving hz).sub (Mean.const 1))
  rw [sub_self,add_zero] at hr
  apply hl.le_of_le hr
  intro ω
  have hc := logMix_support (ν a) r hs (Y ω) (Z ω)
  have hq : logMix (ν a) r s (Z ω) - logMix (ν b) r s (Z ω) ≤
      mix (ν a) r s (Z ω) / mix (ν b) r s (Z ω) - 1 :=
    log_ratio_le (mix_pos _ r _ hs) (mix_pos _ r _ hs)
  simp only [r2,Pi.sub_apply] at hc
  linarith only [hc,hq]

theorem travel_loss (hv : MomentFlow ν) (hrs : Rescaling r s)
    (ht : 0 ≤ t) {h : ℝ} (hb : 0 ≤ t+h) {V : Ω → Space d}
    (hy : MeasurePreserving Y P (law (logMix (ν t) r s)))
    (hz : MeasurePreserving (travel Y V h) P (law (logMix (ν (t+h)) r s))) :
    entropyValue ν r s t - entropyValue ν r s (t+h) ≤
      h*(h*speedSq P V/(2*s) - workPair P (logMix (ν t) r s) Y V) := by
  apply (entropy_coupling hv hrs ht hb hy hz).trans_eq
  have hsub (ω : Ω) (i : Fin d) : travel Y V h ω i - Y ω i = h * V ω i := by
    simp [travel]
  have he (x y : ℝ) : x * (h*y) = h * (x*y) := by ring
  simp only [hsub,mul_pow,he (D _ _ _),integral_const_mul,← Finset.mul_sum]
  unfold speedSq workPair
  ring

end
end Landau.Sharp
