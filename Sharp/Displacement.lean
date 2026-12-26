module
public import Sharp.ScoreClock
public import Sharp.ScoreCoordinate
public import Sharp.ProjectedWork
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

/-- The only observations needed are second moments of positions
and displacements. A may be chosen separately for each coupling. -/
def displacementCost (P : Measure Ω) (μ : Measure (Space d)) (Y V : Ω → Space d)
    (A : Fin d → ℝ) (b : ℝ) :=
  ∑ i, ((∫ ω, Y ω i * V ω i ∂P) / diagonal μ i +
    Real.sqrt (1/b - 1/diagonal μ i) *
      Real.sqrt (∫ ω, (V ω i - A i*Y ω i)^2 ∂P))

omit [IsProbabilityMeasure P] in
theorem step_velocity_mem (hv : MomentFlow ν) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) {h : ℝ} (hh : 0 < h) {V : Ω → Space d}
    (hz : MeasurePreserving (travel Y V h) P (ν (t+h))) (i : Fin d) :
    MemLp (fun ω => V ω i) 2 P := by
  have ha := ((hv.normal (t+h) (by positivity)).velocity i).comp_measurePreserving hz
  have hb := ((hv.normal t ht.le).velocity i).comp_measurePreserving hy
  convert (ha.sub hb).const_mul h⁻¹ using 1
  funext ω
  simp [travel,hh.ne']

/-- A lower bound on all forward displacements with bounded speeds.
No time tangent, score or stochastic representation is assumed. -/
theorem forced_displacement (hv : MomentFlow ν) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) (B : ℝ) {K : ℝ} (hk : K < dissipationAt ν t) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ V : Ω → Space d,
      MeasurePreserving (travel Y V h) P (ν (t+h)) →
      speedSq P V ≤ B → ∀ (A : Fin d → ℝ) (δ : ℝ), MinDiffusion (ν 0) δ →
        K < displacementCost P (ν t) Y V A (bandClock d δ t) := by
  obtain ⟨U,hu,hc⟩ := (score_minimum hv.dim hv ht hy).1
  have hn := hv.normal t ht.le
  obtain ⟨_,he,_⟩ := hv.regular (static_estimate hv.dim) ht
  have ha : ν t ≪ volume := by rw [he]; exact density_ac _
  filter_upwards [forced_raw_work hv ht hy hu hc B hk,self_mem_nhdsWithin] with h hF hh
  intro V hz hb A δ hm
  refine (hF V hz hb).trans_le (Finset.sum_le_sum fun i _ => ?_)
  exact projected_work (hn.diagonal_pos i ha) (hu (.inl i)).1
    (hn.velocity i |>.comp_measurePreserving hy) (step_velocity_mem hv ht hy hh hz i)
    (score_coordinate hn hy hu i) ((hn.mean_second i).preserving hy).value
    (score_clock hv ht hy hu hc hm i) (A i)

end
end Landau.Sharp
