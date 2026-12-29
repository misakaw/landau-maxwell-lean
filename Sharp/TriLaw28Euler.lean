module
public import Sharp.TriLaw28Formula
@[expose] public section
namespace Landau.Sharp
open MeasureTheory Set Filter Topology
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace TriLaw

/-- A jointly continuous complex generator gives a uniform first order Euler
estimate on a compact parameter set, provided the exact interval balance is
known on the nonnegative time half-line. -/
theorem complex_weakEuler_nonneg_uniform {K : Type*} [MetricSpace K]
    {S : Set K} (hS : IsCompact S) {T : ℝ}
    (F G : ℝ → K → ℂ)
    (hG : Continuous (fun p : ℝ × K => G p.1 p.2))
    (hbal : ∀ a b, 0 ≤ a → a ≤ b → ∀ x ∈ S,
      F b x - F a x = ∫ u in a..b, G u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ a step x, a ∈ Icc (0:ℝ) T → 0 < step → step < η →
      a + step ≤ T → x ∈ S →
        ‖F (a+step) x - F a x - step * G a x‖ ≤ ε*step := by
  let A : Set (ℝ × K) := Icc (0:ℝ) T ×ˢ S
  have hA : IsCompact A := by
    dsimp [A]
    exact isCompact_Icc.prod hS
  have hu := hA.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨η,hη,?_⟩
  intro a step x ha hstep hsmall hend hx
  have hline : Continuous (fun u : ℝ => G u x) :=
    hG.comp (continuous_id.prodMk continuous_const)
  have hlineInt : IntervalIntegrable (fun u : ℝ => G u x) volume a (a+step) :=
    hline.intervalIntegrable _ _
  have hconstInt : IntervalIntegrable (fun _ : ℝ => G a x) volume a (a+step) :=
    intervalIntegrable_const
  have hconst : ∫ u in a..a+step, G a x = step*G a x := by
    rw [intervalIntegral.integral_const]
    simp
  have hrepr : F (a+step) x-F a x-step*G a x =
      ∫ u in a..a+step, G u x-G a x := by
    rw [hbal a (a+step) ha.1 (by linarith) x hx, ← hconst,
      ← intervalIntegral.integral_sub hlineInt hconstInt]
  have hpoint : ∀ u ∈ uIoc a (a+step), ‖G u x-G a x‖ ≤ ε := by
    intro u hu'
    rw [uIoc_of_le (by linarith : a ≤ a+step)] at hu'
    have hu0 : u ∈ Icc (0:ℝ) T :=
      ⟨ha.1.trans (le_of_lt hu'.1),hu'.2.trans hend⟩
    have haA : (a,x) ∈ A := ⟨ha,hx⟩
    have huA : (u,x) ∈ A := ⟨hu0,hx⟩
    have hdist : dist (u,x) (a,x) < η := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self,
        max_eq_left (abs_nonneg (u-a)),
        abs_of_nonneg (sub_nonneg.mpr (le_of_lt hu'.1))]
      linarith [hu'.2,hsmall]
    have hc := hclose (u,x) huA (a,x) haA hdist
    simpa only [dist_eq_norm] using hc.le
  have hIntBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=ε) hpoint
  calc
    ‖F (a+step) x-F a x-step*G a x‖ =
        ‖∫ u in a..a+step, G u x-G a x‖ := by rw [hrepr]
    _ ≤ ε*|(a+step)-a| := hIntBound
    _ = ε*step := by rw [show (a+step)-a=step by ring,abs_of_pos hstep]

end TriLaw
end
end Landau.Sharp
