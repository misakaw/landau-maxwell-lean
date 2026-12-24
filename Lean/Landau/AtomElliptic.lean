module

public import Landau.AtomMoment
public import Landau.HighMoments

@[expose] public section

/-! The degeneracy is exactly compensated by the different spatial scales.
This bound holds for every Gaussian regularization, uniformly in the variance. -/

namespace Landau.Velocity
open MeasureTheory Set
noncomputable section
set_option autoImplicit false

theorem MomentFlow.prescribed_eq {d : ℕ} {ν : Curve d} (h : MomentFlow ν)
    {t : ℝ} (ht : 0 ≤ t) : diffusivity (ν t) = prescribed (ν 0) t := by
  funext i
  have he := HighMoments.pairMoment_explicit h.toWeak (h.normal 0 le_rfl).normalized ht i i
  rw [ite_eq_left rfl] at he
  have hq := order_pos h.dim
  unfold diffusivity diagonal prescribed thermalFactor relaxationRate
  rw [he,diffusivity,diagonal]
  have hs : order d ≠ 0 := hq.ne'
  field_simp
  unfold order
  ring

end
end Landau.Velocity

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 340000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

open Dynamics
variable {ν : Curve d} {κ r s : ℝ}

theorem positive_limit (hs : Standard μ) (hd : 2 ≤ d) (i : Fin d) :
    0 < scaledM μ 0 1 i := by
  rw [scaledM_zero,one_mul]
  split
  · exact relaxationRate_pos hd
  · rename_i hi
    exact (hs.diffusivity_nonneg hd i).lt_of_ne (Ne.symm hi)

theorem slice_limit {F : ℝ × ℝ → ℝ} (hc : Continuous F) :
    Tendsto (fun t => F (t,1)) (𝓝[>] (0:ℝ)) (𝓝 (F (0,1))) :=
  ((hc.comp (continuous_id.prodMk (continuous_const (y := (1:ℝ))))).tendsto 0).mono_left
    nhdsWithin_le_nhds

theorem scaled_one_bound (μ : Measure (Space d)) (i : Fin d)
    (hp : κ < scaledM μ 0 1 i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), width μ t i ^ 2 * κ ≤ t * prescribed μ t i := by
  have hcont : Tendsto (fun t => scaledM μ t 1 i) (𝓝[>] (0:ℝ)) (𝓝 (scaledM μ 0 1 i)) :=
    slice_limit (scaledM_cont μ i)
  filter_upwards [hcont.eventually_const_lt hp,self_mem_nhdsWithin] with t hl ht
  have hw := width_scaledM μ (show 0 < t from ht).le 1 i
  rw [mul_one] at hw
  exact (mul_le_mul_of_nonneg_left hl.le (sq_nonneg (width μ t i))).trans_eq hw

theorem uniform_scaled (hs : Standard μ) (hd : 2 ≤ d) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i,
      width μ t i ^ 2 * κ ≤ t * prescribed μ t i := by
  have he : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, a < scaledM μ 0 1 i :=
    eventually_all.mpr fun i => (eventually_lt_nhds
      (positive_limit hs hd i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨κ,hκ,hpos⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), a ∈ Ioo 0 1 from
    Ioo_mem_nhdsGT zero_lt_one).and he).exists
  exact ⟨κ,hκ.1,hκ.2.le,eventually_all.mpr (fun i => scaled_one_bound μ i (hpos i))⟩

theorem smooth_ellipticity (hw : ∀ i, width μ h i ^ 2 * κ ≤ h * prescribed μ h i)
    (hk : κ ≤ 1) (hh : h ∈ Ioc (0:ℝ) 1) (hrs : Rescaling r s) (i : Fin d) :
    width μ h i ^ 2 * κ ≤ h * smoothedCoeff (prescribed μ h) r s i := by
  have hh₁ := mul_le_mul_of_nonneg_left (hw i) (sq_nonneg r)
  have hh₂ := mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (sq_nonneg _) hk).trans (width_sq_le μ hh i)) hrs.2.1.le
  have he := congrArg (fun x => x * (width μ h i ^ 2 * κ)) hrs.2.2
  unfold smoothedCoeff
  linarith only [hh₁,hh₂,he]

theorem h_cap (d : ℕ) (hh : h ∈ Ioc (0:ℝ) 1) :
    h * (decayCap (128*d) h + d) ≤ 65*d := by
  have hs : 0 < h := hh.1
  have hb : 2*h ≤ Real.exp (2*h)-1 := by linarith [Real.add_one_le_exp (2*h)]
  have hq := div_le_div_of_nonneg_left (show 0 ≤ 128*(d:ℝ) by positivity)
    (by positivity : 0 < 2*h) hb
  have he : h * (128*(d:ℝ)/(2*h)) = 64*d := by field_simp; ring
  unfold decayCap
  linarith only [he,mul_le_mul_of_nonneg_left hq hs.le,
    mul_le_mul_of_nonneg_right hh.2 (Nat.cast_nonneg (α := ℝ) d)]

theorem profile_info (hf : MomentFlow ν) (hS : StaticEstimate d) :
    ∃ B : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ r s, Rescaling r s → ∀ i,
      width (ν 0) h i ^ 2 * info (logMix (ν h) r s) i ≤ B := by
  obtain ⟨κ,hk,hk',hκ⟩ := uniform_scaled (hf.normal 0 le_rfl) hf.dim
  refine ⟨65*d/κ,?_⟩
  filter_upwards [hκ,Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with t hw ht
  intro r s hrs i
  have he := smooth_ellipticity hw hk' ⟨ht.1,ht.2.le⟩ hrs i
  rw [← hf.prescribed_eq ht.1.le] at he
  let u := logMix (ν t) r s
  let M := smoothedCoeff (diffusivity (ν t)) r s
  have hi (j : Fin d) : 0 ≤ info u j := energy_nonneg _ _
  have hm : Allowed M := hf.allowed hrs _ ht.1.le
  have hu := Finset.single_le_sum (f := fun j => M j * info u j)
    (fun j _ => mul_nonneg (hm.nonneg j) (hi j)) (Finset.mem_univ i)
  have hv : production u M (order d) ≤ decayCap (128*d) t := hf.smoothed_cap hS hrs ht.1
  have hr := div_nonneg (rotation_nonneg (u := u)) (order_pos hf.dim).le
  have hb : M i * info u i ≤ decayCap (128*d) t + d := by
    unfold production fisher at hv
    linarith only [hu,hv,hr]
  rw [le_div_iff₀ hk,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right he (hi i)).trans (by
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb ht.1.le).trans (h_cap _ ⟨ht.1,ht.2.le⟩))

end
end Landau.Velocity.Atom
