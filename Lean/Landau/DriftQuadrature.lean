module

public import Landau.MaxwellDiffusion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

/-! A deterministic estimate separating the time integral from the
Itô sums. We include intervals of length zero and allow T = 0. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {d : ℕ} {k l n : ℕ} {t s δ : ℝ}


variable {T r : ℝ} {π : ℕ → ℝ} {N : ℕ} {g : ℝ → Space d}

def testVec (z : Space d) : Space d →L[ℝ] ℝ :=
  ∑ i, z i • (ContinuousLinearMap.proj i : Space d →L[ℝ] ℝ)

theorem testVec_apply (z x : Space d) : testVec z x = ∑ i, z i * x i := by
  simp [testVec]

theorem testVec_self (z : Space d) : testVec z z = r2 z := by
  simp only [testVec_apply,r2,pow_two]

theorem testVec_bound (z x : Space d) (a : ℝ) :
    2*a*testVec z x ≤ r2 z + a^2*r2 x := by
  simp only [testVec_apply,r2,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (z i - a*x i)]

def blockEnergy (g : ℝ → Space d) (s t : ℝ) :=
  ∫ u in s..t, r2 (g u - g s)

def quadError (g : ℝ → Space d) (T : ℝ) (π : ℕ → ℝ) (N : ℕ) :=
  (∫ u in (0:ℝ)..T, g u) - ∑ i ∈ Finset.range N, (π (i+1)-π i) • g (π i)

theorem blockEnergy_bound (hg : Continuous g) (hst : s ≤ t) (a : ℝ) (z : Space d) :
    2*a*testVec z ((∫ u in s..t, g u) - (t-s) • g s) ≤
      (t-s)*r2 z + a^2 * blockEnergy g s t := by
  let f (u : ℝ) := g u - g s
  have hf : Continuous f := hg.sub continuous_const
  have he : Continuous (fun u => r2 (f u)) := smooth_r2.continuous.comp hf
  have hi := intervalIntegral.integral_mono_on (μ := volume) (f := fun u => 2*a*testVec z (f u))
    (g := fun u => r2 z + a^2*r2 (f u)) hst
    ((continuous_const.mul ((testVec z).continuous.comp hf) :
      Continuous (fun u => 2*a*testVec z (f u))).intervalIntegrable _ _)
    ((continuous_const.add (continuous_const.mul he) :
      Continuous (fun u => r2 z + a^2*r2 (f u))).intervalIntegrable _ _)
    (fun u _ => testVec_bound z (f u) a)
  rw [intervalIntegral.integral_const_mul,(testVec z).intervalIntegral_comp_comm
      (hf.intervalIntegrable _ _),
    intervalIntegral.integral_add (g := fun u => a^2*r2 (f u)) intervalIntegrable_const
      ((continuous_const.mul he).intervalIntegrable _ _),intervalIntegral.integral_const,
    smul_eq_mul,intervalIntegral.integral_const_mul] at hi
  have hu : (∫ u in s..t, f u) = (∫ u in s..t, g u) - (t-s) • g s := by
    unfold f
    rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [hu] at hi
  exact hi

theorem Partition.quad_bound (h : Partition π N T r) (hg : Continuous g) :
    r2 (quadError g T π N) ≤
      (1+T)^2 * ∑ i ∈ Finset.range N, blockEnergy g (π i) (π (i+1)) := by
  let z := quadError g T π N
  have hs := Finset.sum_le_sum (s := Finset.range N) fun i _ =>
    blockEnergy_bound hg (h.mono i.le_succ) (1+T) z
  have he := intervalIntegral.sum_integral_adjacent_intervals
    (μ := volume) (a := π) (n := N) fun _ _ => hg.intervalIntegrable _ _
  rw [← Finset.mul_sum,← map_sum,Finset.sum_sub_distrib,he,Finset.sum_add_distrib,
    ← Finset.sum_mul,Finset.sum_range_sub,← Finset.mul_sum,h.endpt,h.start,sub_zero] at hs
  change 2*(1+T)*testVec z z ≤ T * r2 z + _ at hs
  rw [testVec_self] at hs
  have ht : 0 ≤ T := h.start ▸ h.endpt ▸ h.mono (Nat.zero_le N)
  change r2 z ≤ _
  linarith only [hs,r2_nonneg z,mul_nonneg ht (r2_nonneg z)]

end
end Landau.Velocity.Walk
