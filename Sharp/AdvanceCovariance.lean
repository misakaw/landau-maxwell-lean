module
public import Sharp.Displacement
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

def varianceRate (ν : Curve d) (t : ℝ) (i : Fin d) : ℝ :=
  relaxationRate d * (1 - diagonal (ν t) i)

theorem variance_slope (hv : MomentFlow ν) (ht : 0 < t) (i : Fin d) :
    Tendsto (fun h => (diagonal (ν (t+h)) i - diagonal (ν t) i)/h)
      (𝓝[>] (0:ℝ)) (𝓝 (varianceRate ν t i)) := by
  have he (x : ℝ) (hx : 0 ≤ x) : diagonal (ν x) i =
      1+thermalFactor d x*(diagonal (ν 0) i-1) := by
    have hm := hv.covariance_formula (hv.normal 0 le_rfl).normalized hx i i
    rw [ite_eq_left rfl] at hm
    unfold Velocity.diagonal
    linarith only [hm]
  have hr : HasDerivAt (thermalFactor d) (-relaxationRate d * thermalFactor d t) t := by
    rw [mul_comm]
    simpa only [mul_one] using!
      (((hasDerivAt_id' t).const_mul (-relaxationRate d)).exp)
  have hh := (hr.mul_const (diagonal (ν 0) i-1)).const_add (1:ℝ)
  have hl := hh.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE _)
  have hval : -relaxationRate d*thermalFactor d t*(diagonal (ν 0) i-1) =
      varianceRate ν t i := by
    rw [varianceRate, he t ht.le]
    ring
  rw [hval] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh'
  have hp : 0 < h := hh'
  rw [he (t+h) (by positivity),he t ht.le,smul_eq_mul,div_eq_mul_inv,mul_comm]

omit [IsProbabilityMeasure P] in
theorem advance_covariance (hv : MomentFlow ν) (ht : 0 < t)
    (hy : MeasurePreserving Y P (ν t)) {h : ℝ} (hh : 0 < h) {V : Ω → Space d}
    (hz : MeasurePreserving (travel Y V h) P (ν (t+h))) (i : Fin d) :
    (∫ ω, Y ω i * V ω i ∂P) ≤
       ((diagonal (ν (t+h)) i - diagonal (ν t) i)/h)/2 := by
  have hm := (hv.normal t ht.le)
  have hu := (hm.mean_second i).preserving hy
  have hz' := ((hv.normal (t+h) (by positivity)).mean_second i).preserving hz
  have hi := step_velocity_mem hv ht hy hh hz i
  have hp : Mean P (∫ ω, Y ω i * V ω i ∂P) (fun ω => Y ω i * V ω i) :=
    ⟨((hm.velocity i).comp_measurePreserving hy).integrable_mul hi,rfl⟩
  have hc := (hu.add (hp.scale (2*h))).le_of_le hz' (by
    intro ω
    simp only [travel]
    linarith only [sq_nonneg (h*V ω i)])
  rw [le_div_iff₀ (by norm_num),le_div_iff₀ hh]
  linarith only [hc]

end
end Landau.Sharp
