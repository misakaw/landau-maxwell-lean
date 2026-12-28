module
public import Sharp.AngleLaw28UI
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace AngleLaw28

/-- Compact-domain complex version of the uniform Euler estimate. The
generator is only assumed continuous on the physical time interval, so this
does not add a whole-real-line regularity assumption. -/
theorem complexWeakEuler_nonneg_uniform {K : Type*} [MetricSpace K] {S : Set K}
    (hS : IsCompact S) {T : ℝ}
    (F G : ℝ → K → ℂ)
    (hG : ContinuousOn (fun p : ℝ × K => G p.1 p.2) (Icc (0:ℝ) T ×ˢ S))
    (hbal : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ x ∈ S,
      F b x-F a x = ∫ u in a..b, G u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ a step x, a ∈ Icc (0:ℝ) T → step ∈ Ico (0:ℝ) η →
      a+step ≤ T → x ∈ S →
        ‖F (a+step) x-F a x-(step:ℂ)*G a x‖ ≤ ε*step := by
  let A : Set (ℝ × K) := Icc (0:ℝ) T ×ˢ S
  have hA : IsCompact A := by
    dsimp [A]
    exact isCompact_Icc.prod hS
  obtain ⟨η,hη,hclose⟩ :=
    Metric.uniformContinuousOn_iff.mp (hA.uniformContinuousOn_of_continuous hG) ε hε
  refine ⟨η,hη,?_⟩
  intro a step x ha hstep hend hx
  by_cases hz : step = 0
  · subst step
    simp
  have hpos : 0 < step := lt_of_le_of_ne hstep.1 (Ne.symm hz)
  have hsmall : step < η := hstep.2
  have hline : ContinuousOn (fun u : ℝ => G u x) (Icc (0:ℝ) T) := by
    exact hG.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun u hu => ⟨hu,hx⟩)
  have hlineAB : ContinuousOn (fun u : ℝ => G u x) (Icc a (a+step)) :=
    hline.mono (Icc_subset_Icc ha.1 hend)
  have hlineInt : IntervalIntegrable (fun u : ℝ => G u x) volume a (a+step) :=
    hlineAB.intervalIntegrable_of_Icc (by linarith)
  have hconstInt : IntervalIntegrable (fun _ : ℝ => G a x) volume a (a+step) :=
    intervalIntegrable_const
  have hconst : ∫ u in a..a+step, G a x = (step:ℂ)*G a x := by
    rw [intervalIntegral.integral_const]
    simp
  have hrepr : F (a+step) x-F a x-(step:ℂ)*G a x =
      ∫ u in a..a+step, G u x-G a x := by
    rw [hbal a (a+step) ha.1 (by linarith) hend x hx, ← hconst,
      ← intervalIntegral.integral_sub hlineInt hconstInt]
  have hpoint : ∀ u ∈ uIoc a (a+step), ‖G u x-G a x‖ ≤ ε := by
    intro u hu
    rw [uIoc_of_le (by linarith : a ≤ a+step)] at hu
    have huT : u ∈ Icc (0:ℝ) T :=
      ⟨ha.1.trans (le_of_lt hu.1),hu.2.trans hend⟩
    have haA : (a,x) ∈ A := ⟨ha,hx⟩
    have huA : (u,x) ∈ A := ⟨huT,hx⟩
    have hdist : dist (u,x) (a,x) < η := by
      rw [Prod.dist_eq, Real.dist_eq, dist_self,
        max_eq_left (abs_nonneg (u-a)),
        abs_of_nonneg (sub_nonneg.mpr (le_of_lt hu.1))]
      linarith [hu.2,hsmall]
    have hc := hclose (u,x) huA (a,x) haA hdist
    simpa only [dist_eq_norm] using hc.le
  have hIntBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=ε) hpoint
  calc
    ‖F (a+step) x-F a x-(step:ℂ)*G a x‖ =
        ‖∫ u in a..a+step, G u x-G a x‖ := by rw [hrepr]
    _ ≤ ε*|(a+step)-a| := hIntBound
    _ = ε*step := by rw [show (a+step)-a=step by ring,abs_of_pos hpos]

end AngleLaw28
end
end Landau.Sharp
