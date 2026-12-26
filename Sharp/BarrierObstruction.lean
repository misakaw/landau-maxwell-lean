module
public import Sharp.BarrierFloor
public import Sharp.ColdOptimum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000

open Landau.Dynamics Landau.Velocity.Walk


/-- Algebraic information about a slice, without the evolution equations. -/
def SliceBounds {d : ℕ} (t : ℝ) (T I : Fin d → ℝ) : Prop :=
  (∀ i, 0 ≤ T i) ∧ ∑ i, T i = (d:ℝ) ∧
    (∀ i, 1/(1-thermalFactor d t+thermalFactor d t*T i) ≤ I i) ∧
    (∀ i, fisherClock d t*I i ≤ 1)

def signedProxy {d : ℕ} (t : ℝ) (T I : Fin d → ℝ) :=
  heatRatio d t * scale t^2 * (∑ i, (3*T i-5/2)*I i) / order d

theorem proxy_attained {d : ℕ} {t : ℝ} (hd : 2 ≤ d) (ht : 0 < t) :
    ∃ T I : Fin d → ℝ, SliceBounds t T I ∧ signedProxy t T I = extremeBound d t := by
  have hq := order_pos hd
  have hs := scale_range ht
  have hr := thermal_strict hd ht
  have hp : 0 < fisherClock d t :=
    (mul_pos (heatRatio_pos hd _) (sq_pos_of_pos hs.1)).trans_le
      (damped_clock hd ht.le)
  have hm := (clock_cold hd ht).trans
    (mul_le_of_le_one_left (sub_nonneg.mpr hr.le) hs.2.le)
  obtain ⟨T,I,hT,he,hi,hj,hval⟩ := cold_optimum hd (thermalFactor_pos d t).le hr hp hm
  refine ⟨T,I,⟨hT,he,hi,hj⟩,?_⟩
  rw [signedProxy,hval,extremeBound]
  field_simp

theorem offset_above_one {d : ℕ} (hd : 2 ≤ d) : 1 < offsetRoot d := by
  have hq := order_pos hd
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp := offsetRoot_pos hd
  by_contra! h
  have hh : (offsetRoot d)^2/(d:ℝ) ≤ 1 := by
    rw [div_le_one (by linarith : (0:ℝ) < d)]
    nlinarith
  linarith only [hh,h,offsetRoot_eq hd,show 0 ≤ 1/(2*order d) by positivity]

/-- No nonnegative comparison profile with overhead at most one
    can meet the scalar differential test for *every* algebraic slice.
    The kinetic evolution imposes further constraints. -/
theorem no_slice_barrier {d : ℕ} (hd : 2 ≤ d) (p g : ℝ → ℝ) :
    ¬ (∀ᶠ t in 𝓝[>] (0:ℝ), p t ∈ Icc (0:ℝ) 1 ∧
      HasDerivAt (fun r => scale r * p r) (g t) t ∧
      ∀ T I : Fin d → ℝ, SliceBounds t T I →
        2*Real.exp (-2*t)*(signedProxy t T I - (p t)^2/(d:ℝ)) ≤ g t) := by
  intro h
  apply (offset_above_one hd).not_ge
  apply extreme_barrier_floor hd zero_le_one (p := p) (g := g)
  filter_upwards [h,self_mem_nhdsWithin] with t hh ht
  obtain ⟨T,I,hw,he⟩ := proxy_attained hd ht
  rw [← he]
  exact ⟨hh.1,hh.2.1,hh.2.2 T I hw⟩

end
end Landau.Sharp
