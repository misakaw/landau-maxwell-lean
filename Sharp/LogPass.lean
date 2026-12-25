module
public import Sharp.LogSlice
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {ν : Curve d} {t a b : ℝ}




/-- Unconditional late-time comparison on the original weak flow.
The proof only differentiates Gaussian regularizations almost everywhere. -/
theorem log_late (hv : MomentFlow ν) (ha : logTime d ≤ a) (hab : a ≤ b) :
    scale b * (ScaledD ν b - ((d:ℝ)+1)) ≤ scale a * (ScaledD ν a - ((d:ℝ)+1)) := by
  have ha₀ := (logTime_pos hv.dim).trans_le ha
  refine le_of_tendsto_of_tendsto' (scaled_limit hv (ha₀.trans_le hab) _)
    (scaled_limit hv ha₀ _) fun n => ?_
  have h := hv.smoothed (b := b) (rescaling_reg n) ha₀.le
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (h.rate_integrable hab)
  apply integrated_scaled hab _ _ hi (fun x hx => h.balance hx)
  apply (ae_restrict_iff' measurableSet_Icc).mp
  filter_upwards [h.regular_ae hab,ae_restrict_mem measurableSet_Icc] with x hreg hx
  have := h.probability x hx
  exact log_slice hv (ha.trans hx.1) (rescaling_reg n) hreg

theorem log_continue (hv : MomentFlow ν) (ha : logTime d ≤ a) (hab : a ≤ b)
    (h : ScaledD ν a ≤ (d:ℝ)+1) : ScaledD ν b ≤ (d:ℝ)+1 := by
  have ha₀ := (logTime_pos hv.dim).trans_le ha
  have hn := (log_late hv ha hab).trans (mul_nonpos_of_nonneg_of_nonpos
    (scale_range ha₀).1.le (sub_nonpos.mpr h))
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hn (scale_range (ha₀.trans_le hab)).1)


/-- Both independent time cutoffs are kept, including in low dimensions. -/
def GapRegion (μ : Measure (Space d)) (t : ℝ) : Prop :=
  Remaining μ t ∧ t ≤ logTime d

theorem gap_iff [NeZero d] (hd : 2 ≤ d) (E : Experiment d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔
      ∀ ρ : Measure (Space d), Standard ρ → BoundedStart ρ →
        ∀ t, GapRegion ρ t → ScaledD (E.pathLaw ρ) t ≤ (d:ℝ)+1 := by
  rw [remaining_iff hd E]
  constructor
  · exact fun h ρ hs hb τ hr => h ρ hs hb τ hr.1
  intro h ρ hs hb τ hr
  rcases le_total τ (logTime d) with ht | ht
  · exact h ρ hs hb τ ⟨hr,ht⟩
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  apply log_continue hv le_rfl ht
  by_cases hx : Remaining ρ (logTime d)
  · exact h ρ hs hb _ ⟨hx,le_rfl⟩
  obtain ⟨_,hl,i,hi⟩ := hr
  refine excluded_early hv (logTime_pos hd) ?_ (ht.trans hl) (he.symm ▸ hx)
  rw [he]
  exact ⟨i,lt_of_le_of_lt (le_max_left _ _) hi⟩

#print axioms log_late
#print axioms log_continue
#print axioms gap_iff

end
end Landau.Sharp
