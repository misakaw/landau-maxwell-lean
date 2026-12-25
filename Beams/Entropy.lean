module

public import Beams.Scale

@[expose] public section

namespace Landau.Velocity.Twin
open MeasureTheory Set Filter Topology Atom Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h r s : ℝ}

/-- A one-sided Gaussian entropy comparison for one summand of a mixture.
The weight is included in u. The density of the entire mixture is m. -/
theorem scalar_lower {m J u a : ℝ} (hm : 0 < m) (hJ : 0 < J)
    (hu : 0 ≤ u) (hle : u ≤ m) :
    -(u * (Real.log m + Real.log J)) ≤ a*u + Real.exp (-a-1)/J := by
  let b := (-a-1) + (-Real.log m + -Real.log J)
  have h := (mul_le_mul_of_nonneg_left (Real.add_one_le_exp b) hu).trans
    (mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le)
  have he : m * Real.exp b = Real.exp (-a-1)/J := by
    rw [show b = (-a-1) + (-Real.log m + -Real.log J) from rfl, Real.exp_add,
      Real.exp_add, Real.exp_neg, Real.exp_neg, Real.exp_log hm, Real.exp_log hJ]
    field_simp
  rw [he] at h
  unfold b at h
  linarith

def tailMass (d : ℕ) := ∫ x : Space d, Real.exp (-r2 x - 1)

theorem gaussian_reference (μ : Measure (Space d)) (z : Space d) (hh : 0 < h) :
    Mean volume (tailMass d) (fun v =>
      Real.exp (-r2 (toAtom μ z h v)-1) / jac μ h) := by
  have hp := (jac_pos μ hh).ne'
  constructor
  · apply integrable_of_scale μ z hh
    simp only [to_from μ z hh,mul_div_cancel₀ _ hp]
    exact entropy_tail_gauss_term.integrable
  · rw [← integral_scale μ z hh]
    simp only [to_from μ z hh,mul_div_cancel₀ _ hp,tailMass]

variable {ν : Curve d} {ι : Type*} [Fintype ι] {A : Cloud ι d}

/-- Testing against the rescaled Gaussian on each branch gives the
logarithmic entropy cost of the common volume element. This is a
one-sided estimate, so no limiting entropy or profile is needed. -/
theorem cloud_lower [NeZero d] (hv : MomentFlow ν) (he : ν 0 = A.start) :
    ∃ K : ℝ, ∀ h ∈ Ioc (0:ℝ) 1, ∀ r : ℝ, Rescaling r (h^2) →
      -Real.log (jac A.start h) - K ≤ entropyValue ν r (h^2) h := by
  choose C hC using fun i => branch_moment A.start (A.z i)
  refine ⟨∑ i, (A.p i * C i + tailMass d),fun h hh r hr => ?_⟩
  let J := jac A.start h
  let f := mix (ν h) r (h^2)
  let g := fun i => mix (component A.start h (A.z i)) r (h^2)
  let a := fun i v => r2 (toAtom A.start (r • A.z i) h v)
  let b := fun i v => A.p i * (a i v * g i v) + Real.exp (-a i v - 1) / J
  have hn := hv.normal h hh.1.le
  let _ := hn.prob
  have hJ : 0 < J := jac_pos _ hh.1
  have hsum (v : Space d) : f v = ∑ i, A.p i * g i v := by
    unfold f g mix
    rw [Cloud.representation hv he hh,Cloud.combined]
    exact A.integral_combination (fun _ => integrable_kernel_right v r _ hr.2.1)
  have hb (i : ι) : Integrable (b i) ∧ (∫ v, b i v) ≤ A.p i * C i + tailMass d := by
    obtain ⟨hi,hi'⟩ := hC i h hh r hr
    have hg := gaussian_reference A.start (r • A.z i) hh.1
    refine ⟨(hi.const_mul (A.p i)).add hg.integrable,?_⟩
    unfold b a g J
    rw [integral_add (hi.const_mul (A.p i)) hg.integrable,integral_const_mul,hg.value]
    exact add_le_add (mul_le_mul_of_nonneg_left hi' (A.positive i).le) le_rfl
  have hp (v : Space d) :
      -(f v * Real.log (f v) + Real.log J * f v) ≤ ∑ i, b i v := by
    have hu (i : ι) : 0 ≤ A.p i * g i v :=
      mul_nonneg (A.positive i).le (mix_pos _ _ _ hr.2.1).le
    have hi (i : ι) : -((A.p i * g i v) * (Real.log (f v) + Real.log J)) ≤ b i v := by
      have hl : A.p i * g i v ≤ f v := by
        rw [hsum]
        exact Finset.single_le_sum (fun i _ => hu i) (Finset.mem_univ i)
      have h' := scalar_lower (a := a i v) (mix_pos v r (ν h) hr.2.1) hJ (hu i) hl
      unfold b
      convert h' using 1
      ring
    have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
    rw [Finset.sum_neg_distrib,← Finset.sum_mul,← hsum v] at ht
    exact le_trans (le_of_eq (by ring : -(f v * Real.log (f v) + Real.log J * f v) =
      -(f v * (Real.log (f v) + Real.log J)))) ht
  have hfi : Integrable (fun v => f v * Real.log (f v)) :=
    entropy_slice_integrable _ hn r hr.2.1
  have hf : Mean volume 1 f := mean_mix _ _ hr.2.1
  have hu := integral_mono (hfi.add (hf.integrable.const_mul (Real.log J))).neg
    (integrable_finsetSum Finset.univ (fun i _ => (hb i).1)) hp
  simp only [Pi.neg_apply,Pi.add_apply,integral_neg,
    integral_add hfi (hf.integrable.const_mul (Real.log J)),integral_const_mul,
    hf.value,mul_one,integral_finsetSum _ (fun i _ => (hb i).1)] at hu
  have hbound := hu.trans (Finset.sum_le_sum (fun i _ => (hb i).2))
  change -Real.log J - _ ≤ ∫ v, f v * Real.log (f v)
  linarith only [hbound]

/-- Entropy at one is uniformly bounded over all Gaussian regularizations.
A positive-time Lᵖ estimate suffices for this endpoint. -/
theorem at_one (hv : MomentFlow ν) (hs : StaticEstimate d) :
    ∃ L : ℝ, ∀ r s, Rescaling r s → entropyValue ν r s 1 ≤ L := by
  obtain ⟨p,L,hp,_,hu⟩ := hv.uniform_power hs zero_lt_one
  refine ⟨(p-1)⁻¹ * L,fun r s hr => ?_⟩
  let f := mix (ν 1) r s
  have h1 : 1 < p := hp.symm.lt
  have hn := hv.normal 1 zero_le_one
  let _ := hn.prob
  have hm := hu r s hr
  have hfi : Integrable (fun v => f v * Real.log (f v)) :=
    entropy_slice_integrable _ hn r hr.2.1
  have hl (v : Space d) : f v * Real.log (f v) ≤ (p-1)⁻¹ * (f v)^p := by
    rcases le_total 1 (f v) with hv'|hv'
    · exact entropy_large_bound hv' h1
    have hx : 0 < f v := mix_pos v r _ hr.2.1
    have hy := Real.log_nonpos hx.le hv'
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos hx.le hy) (by positivity)
  apply (integral_mono hfi (hm.integrable.const_mul (p-1)⁻¹) hl).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hm.bound (by positivity)

end
end Landau.Velocity.Twin
