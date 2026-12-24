module

public import Landau.WalkSystem
public import Mathlib.MeasureTheory.Measure.Prokhorov

@[expose] public section

/-!
# Weak limits with a common second moment bound

One fixed ultrafilter refining the usual limit of natural numbers is
used for every time and every parameter. All compactly supported test
pairings therefore pass to the same limits, with no measurability-in-time
assumption at this stage.
-/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {d : ℕ} {μ : Measure (Space d)} {C : ℝ}

def refineNat : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ)).toFilter

instance : NeBot refineNat := Ultrafilter.neBot _

theorem refine_le : refineNat ≤ atTop := Ultrafilter.of_le _

def momentSet (d : ℕ) (C : ℝ) : Set (ProbabilityMeasure (Space d)) :=
  {ν | Integrable weight (ν : Measure (Space d)) ∧ (∫ x, weight x ∂(ν : Measure (Space d))) ≤ C}

theorem norm_weight (x : Space d) : ‖x‖ ≤ weight x := by
  unfold weight
  nlinarith [norm_sq x,sq_nonneg (‖x‖-1)]

theorem tail_bound [IsFiniteMeasure μ] (hi : Integrable weight μ)
    (hb : (∫ x, weight x ∂μ) ≤ C) {R : ℝ} (hr : 0 < R) :
    μ.real (Metric.closedBall 0 R)ᶜ ≤ C/R := by
  have hs : (Metric.closedBall (0:Space d) R)ᶜ ⊆ {x | R ≤ weight x} := by
    intro x hx
    rw [mem_compl_iff,Metric.mem_closedBall,dist_zero_right,not_le] at hx
    exact hx.le.trans (norm_weight x)
  refine (measureReal_mono (μ := μ) hs).trans ?_
  rw [le_div_iff₀ hr,mul_comm]
  exact (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => (weight_pos x).le) hi R).trans hb

theorem tight (d : ℕ) (C : ℝ) : IsCompact (closure (momentSet d C)) := by
  apply isCompact_closure_of_isTightMeasureSet
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨a,_,ha,hb⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have ha' := ENNReal.ofReal_pos.mp ha
  let R := (|C|+1)/a
  have hr : 0 < R := by unfold R; positivity
  refine ⟨Metric.closedBall 0 R,isCompact_closedBall _ _,?_⟩
  rintro _ ⟨ν,⟨hi,hc⟩,rfl⟩
  apply le_trans _ hb.le
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal ha'.le]
  refine (tail_bound hi hc hr).trans ((div_le_iff₀ hr).mpr ?_)
  rw [show a*R = |C|+1 by unfold R; field_simp]
  exact (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)

theorem exists_limit (P : ℕ → ProbabilityMeasure (Space d))
    (h : ∀ᶠ n in refineNat, P n ∈ momentSet d C) :
    ∃ ν, Tendsto P refineNat (𝓝 ν) := by
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hs : closure (momentSet d C) ∈ u.map P := by
    rw [Ultrafilter.mem_map]
    exact h.mono fun _ hn => subset_closure hn
  obtain ⟨ν,_,ht⟩ := (tight d C).ultrafilter_le_nhds' (u.map P) hs
  rw [Ultrafilter.coe_map] at ht
  exact ⟨ν,ht⟩

theorem pair_limit {P : ℕ → ProbabilityMeasure (Space d)} {ν : ProbabilityMeasure (Space d)}
    (ht : Tendsto P refineNat (𝓝 ν)) {φ : Space d → ℝ}
    (hφ : Continuous φ) {B : ℝ} (hb : ∀ x, ‖φ x‖ ≤ B) :
    Tendsto (fun n => pairing (P n) φ) refineNat (𝓝 (pairing ν φ)) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (.ofNormedAddCommGroup φ hφ B hb)

theorem compact_pair_limit {P : ℕ → ProbabilityMeasure (Space d)} {ν : ProbabilityMeasure (Space d)}
    (ht : Tendsto P refineNat (𝓝 ν)) {φ : Space d → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (P n) φ) refineNat (𝓝 (pairing ν φ)) := by
  obtain ⟨_,hb⟩ := hc.exists_bound_of_continuous hφ
  exact pair_limit ht hφ hb

end
end Landau.Velocity.Walk
