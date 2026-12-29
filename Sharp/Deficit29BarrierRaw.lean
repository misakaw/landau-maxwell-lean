module
public import Sharp.Deficit29BarrierCore
@[expose] public section
namespace Landau.Sharp
open Set
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- Raw-variable form of the Taylor remainder barrier. The regular-singular
unknown `u` is the coefficient of the raw error after its prescribed power
`S^(K+1) r^(p_i+K+1)` has been factored out. -/
theorem deficit29_raw_error_barrier
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : ℝ} (hT : 0 < T) (K : ℕ) (S : ℝ) (hS : 0 < S)
    (p : ι → ℕ) (u : ι → ℝ → ℝ) (x : ι → ℝ → ℝ)
    (a : ℝ → ι → ι → ℝ) (q : ℝ → ι → ℝ)
    (e R : ι → ℝ) (Abar : ι → ι → ℝ)
    (hcont : ∀ i, ContinuousOn (u i) (Icc 0 T))
    (hinit : ∀ i, |u i 0| ≤ e i)
    (he : ∀ i, 0 < e i)
    (hR : ∀ i, 0 ≤ R i)
    (hAbar : ∀ i j, 0 ≤ Abar i j)
    (hA : ∀ i j r, r ∈ Ioc 0 T → |a r i j| ≤ Abar i j)
    (hq : ∀ i r, r ∈ Ioc 0 T → |q r i| ≤ R i)
    (hbar : ∀ i, ((p i + K + 1 : ℕ) : ℝ) * e i >
      (∑ j, Abar i j * e j) + R i)
    (hode : ∀ i r, r ∈ Ioc 0 T →
      HasDerivAt (u i)
        ((∑ j, a r i j * u j r + q r i - ((p i + K + 1 : ℕ) : ℝ) * u i r) / r) r)
    (hscale : ∀ i r, r ∈ Ioc 0 T →
      x i r = S ^ (K + 1) * r ^ (p i + K + 1) * u i r)
    (hzero : ∀ i, x i 0 = 0) :
    ∀ i r, r ∈ Icc 0 T →
      |x i r| ≤ e i * S ^ (K + 1) * r ^ (p i + K + 1) := by
  have hu := deficit29_componentwise_barrier hT u a q
    (fun i => ((p i + K + 1 : ℕ) : ℝ)) e R Abar
    hcont hinit he hR hAbar hA hq hbar hode
  intro i r hr
  rcases hr with ⟨hr0, hrT⟩
  by_cases hzr : r = 0
  · subst r
    simp [hzero]
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hzr)
    have hscale' := hscale i r ⟨hrpos, hrT⟩
    rw [hscale']
    have hu' := hu i r ⟨hr0, hrT⟩
    have hfac : 0 ≤ S ^ (K + 1) * r ^ (p i + K + 1) :=
      mul_nonneg (pow_nonneg hS.le _) (pow_nonneg hr0 _)
    calc
      |S ^ (K + 1) * r ^ (p i + K + 1) * u i r| =
          S ^ (K + 1) * r ^ (p i + K + 1) * |u i r| := by
        rw [abs_mul, abs_of_nonneg hfac]
      _ ≤ S ^ (K + 1) * r ^ (p i + K + 1) * e i :=
        mul_le_mul_of_nonneg_left hu' hfac
      _ = e i * S ^ (K + 1) * r ^ (p i + K + 1) := by ring

end
end Landau.Sharp
