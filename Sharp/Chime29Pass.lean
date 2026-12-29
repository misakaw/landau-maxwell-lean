module
public import Sharp.Chime29Expansion
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Chime
variable {d : ℕ}

open HighLaw28 (phase)
variable {μ : Measure (Space d)} {ρ : ℕ → Measure (Space d)} {n m : ℕ} {k : Space d}
open Landau.Sharp.Dual

theorem Converges.characteristic [IsProbabilityMeasure μ] (h : Converges ρ μ) (ht : Tails μ)
    (ha : ∀ᶠ i in atTop, IsProbabilityMeasure (ρ i) ∧ Moments (ρ i)) (k : Space d) :
    Tendsto (fun i => coordinateCharFun (ρ i) k) atTop (𝓝 (coordinateCharFun μ k)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₄ : 0 < ε/4 := by positivity
  have he : Tendsto (error μ k) atTop (𝓝 0) := remainder_zero ht k
  obtain ⟨n,hn⟩ := (he.eventually (gt_mem_nhds h₄)).exists
  have hx := (Metric.tendsto_nhds.mp (h.series_limit k (orderAt n))) (ε/4) h₄
  have hy := (h.error_limit k n).eventually (gt_mem_nhds (show error μ k n < ε/2 by
    linarith only [hn,h₄]))
  have hb := series_gap (μ:=μ) (by intro n z hz; exact ht.poly hz) k n
  filter_upwards [ha,hx,hy] with i hi hl hu
  have : IsProbabilityMeasure (ρ i) := hi.1
  have hm := series_gap hi.2 k n
  refine (dist_triangle _ (series (ρ i) k (orderAt n)) _).trans_lt ?_
  refine (add_le_add hm (dist_triangle _ (series μ k (orderAt n)) _)).trans_lt ?_
  rw [dist_comm (series μ k (orderAt n))]
  linarith only [hn,hb,hl,hu]

theorem Converges.weak [IsProbabilityMeasure μ] (h : Converges ρ μ) (ht : Tails μ)
    (ha : ∀ᶠ i in atTop, IsProbabilityMeasure (ρ i) ∧ Moments (ρ i))
    (φ : Space d → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun n => pairing (ρ n) φ) atTop (𝓝 (pairing μ φ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 ha
  apply (tendsto_add_atTop_iff_nat N).mp
  exact coordinateCharFun_tendsto_pairing (fun n => ρ (n+N)) μ
    (fun n => (hN _ (Nat.le_add_left N n)).1) inferInstance
    (fun k => (h.characteristic ht ha k).comp (tendsto_add_atTop_nat N)) φ hφ hc

#print axioms Converges.characteristic
#print axioms Converges.weak

end Chime
end
end Landau.Sharp
