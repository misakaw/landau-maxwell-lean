module
public import Sharp.AngleLaw28Balance
public import Sharp.Arc28Clock
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace AngleLaw28

/-- A continuous weak Fourier balance has a uniform local Euler remainder
on every compact set of Fourier parameters. The only regularity used here
is joint continuity of the time-dependent generator. -/
theorem weakEuler_uniform {K : Type*} [MetricSpace K] {S : Set K}
    (hS : IsCompact S) {T : ℝ}
    (F G : ℝ → K → ℝ)
    (hG : Continuous (fun p : ℝ × K => G p.1 p.2))
    (hbal : ∀ a b, a ≤ b → ∀ x ∈ S,
      F b x-F a x = ∫ u in a..b, G u x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ a h x, a ∈ Icc (0:ℝ) T → 0 < h → h < η →
      a+h ≤ T → x ∈ S →
        |F (a+h) x-F a x-h*G a x| ≤ ε*h := by
  let A : Set (ℝ × K) := Icc (0:ℝ) T ×ˢ S
  have hA : IsCompact A := by
    dsimp [A]
    exact isCompact_Icc.prod hS
  have hu := hA.uniformContinuousOn_of_continuous hG.continuousOn
  obtain ⟨η,hη,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨η,hη,?_⟩
  intro a h x ha hh hsmall hend hx
  have hline : Continuous (fun u : ℝ => G u x) :=
    hG.comp (continuous_id.prodMk continuous_const)
  have hlineInt : IntervalIntegrable (fun u : ℝ => G u x) volume a (a+h) :=
    hline.intervalIntegrable _ _
  have hconstInt : IntervalIntegrable (fun _ : ℝ => G a x) volume a (a+h) :=
    intervalIntegrable_const
  have hconst : ∫ u in a..a+h, G a x = h*G a x := by
    rw [intervalIntegral.integral_const]
    simp
  have hrepr : F (a+h) x-F a x-h*G a x =
      ∫ u in a..a+h, G u x-G a x := by
    rw [hbal a (a+h) (by linarith) x hx, ← hconst,
      ← intervalIntegral.integral_sub hlineInt hconstInt]
  have hpoint : ∀ u ∈ uIoc a (a+h),
      ‖G u x-G a x‖ ≤ ε := by
    intro u hu'
    rw [uIoc_of_le (by linarith : a ≤ a+h)] at hu'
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
    rw [Real.norm_eq_abs]
    simpa only [Real.dist_eq] using hc.le
  have hIntBound := intervalIntegral.norm_integral_le_of_norm_le_const
    (C:=ε) hpoint
  calc
    |F (a+h) x-F a x-h*G a x| =
        ‖∫ u in a..a+h, G u x-G a x‖ := by rw [hrepr,Real.norm_eq_abs]
    _ ≤ ε*|(a+h)-a| := hIntBound
    _ = ε*h := by rw [show (a+h)-a=h by ring,abs_of_pos hh]

end AngleLaw28

namespace Arc

variable {q : ℝ} {N : ℕ}

/-- The time coordinate associated with a damping clock. -/
def clockTime (q : ℝ) (N i : ℕ) := -Real.log (clock q N i)

theorem clockTime_start (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) :
    clockTime q N 0 = 0 := by
  simp [clockTime,clock_start hq hN]

theorem clockTime_end (q : ℝ) (hN : 0 < N) :
    clockTime q N N = -Real.log q := by
  simp [clockTime,clock_end q hN]

theorem clockTime_end_exp (T : ℝ) (hN : 0 < N) :
    clockTime (Real.exp (-T)) N N = T := by
  rw [clockTime_end _ hN]
  simp

/-- Each clock interval is exactly the logarithmic time corresponding to
the damping ratio `1-lost`. -/
theorem clockTime_step (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) :
    clockTime q N (i+1)-clockTime q N i =
      -Real.log (1-lost q N i) := by
  have hcur := clock_range hq hN i
  have hnext := clock_range hq hN (i+1)
  have hratio : clock q N (i+1)/clock q N i = 1-lost q N i := by
    rw [clock_step hq hN i]
    field_simp [ne_of_gt hcur.1]
  have hfac : 0 < 1-lost q N i := by
    rw [← hratio]
    exact div_pos hnext.1 hcur.1
  unfold clockTime
  rw [clock_step hq hN i, Real.log_mul (ne_of_gt hcur.1) (ne_of_gt hfac)]
  ring

/-- For `N≥2`, every logarithmic time step is at most `2/N`; hence the
clock grid has mesh tending to zero, uniformly over its step index. -/
theorem lost_time_le (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N)
    (hN2 : 2 ≤ N) (i : ℕ) :
    -Real.log (1-lost q N i) ≤ 2/(N:ℝ) := by
  have hl := lost_range hq hN i
  have hNreal : (2:ℝ) ≤ (N:ℝ) := by exact_mod_cast hN2
  have hmesh : (1:ℝ)/(N:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ)<(N:ℝ))).2
    nlinarith
  have hlhalf : lost q N i ≤ 1/2 := hl.2.trans hmesh
  have hfac : 0 < 1-lost q N i := by linarith [hlhalf]
  calc
    -Real.log (1-lost q N i) = Real.log ((1-lost q N i)⁻¹) :=
      (Real.log_inv _).symm
    _ ≤ (1-lost q N i)⁻¹-1 :=
      Real.log_le_sub_one_of_pos (inv_pos.mpr hfac)
    _ = lost q N i/(1-lost q N i) := by field_simp; ring
    _ ≤ 2*lost q N i := (div_le_iff₀ hfac).2 (by nlinarith [hl.1,hlhalf])
    _ ≤ 2*(1/(N:ℝ)) := mul_le_mul_of_nonneg_left hl.2 (by norm_num)
    _ = 2/(N:ℝ) := by ring

theorem clockMesh_tendsto (hq : q ∈ Icc (1/2:ℝ) 1) :
    ∀ ε, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∀ i, |clockTime q N (i+1)-clockTime q N i| < ε := by
  intro ε hε
  have hlim : Tendsto (fun N : ℕ => (2:ℝ)/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,hlim.eventually (Iio_mem_nhds hε)] with N hN hNε
  have hNp : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  intro i
  have hnonneg : 0 ≤ -Real.log (1-lost q N i) := by
    have hl := lost_range hq hNp i
    have hfactor0 : 0 ≤ 1-lost q N i := by
      have hNreal : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hmesh : (1:ℝ)/(N:ℝ) ≤ 1 := by
        exact div_le_one_of_le₀ hNreal (by positivity)
      linarith [hl.2.trans hmesh]
    have hfactor1 : 1-lost q N i ≤ 1 := by linarith [hl.1]
    exact neg_nonneg.mpr (Real.log_nonpos hfactor0 hfactor1)
  rw [clockTime_step hq hNp]
  rw [abs_of_nonneg hnonneg]
  exact lt_of_le_of_lt (lost_time_le hq hNp hN2 i) hNε

end Arc

end
end Landau.Sharp
