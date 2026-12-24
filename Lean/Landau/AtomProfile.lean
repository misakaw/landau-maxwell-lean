module

public import Landau.AtomWeakLimit

@[expose] public section

/-! Uncut rescaled densities and their restrictions to the nearest-point partition. -/

namespace Landau.Velocity.Atom
open MeasureTheory Set Filter Topology Walk
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000

variable {d : ℕ} {μ : Measure (Space d)} {z : Space d} {h t : ℝ}

variable {ι : Type*} [Fintype ι]


variable {f g φ : Space d → ℝ}

def profile (μ : Measure (Space d)) (z : Space d) (h : ℝ) (f : Space d → ℝ) (x : Space d) :=
  jac μ h * f (fromAtom μ z h x)

theorem profile_density (μ : Measure (Space d)) (z : Space d) (hh : 0 < h) (hf : Density f) :
    Density (profile μ z h f) :=
  ⟨integrable_scale μ z hh hf.integrable,fun _ => mul_nonneg (jac_pos μ hh).le (hf.nonneg _)⟩

theorem profile_mass (μ : Measure (Space d)) (z : Space d) (hh : 0 < h) (f : Space d → ℝ) :
    (∫ x, profile μ z h f x) = ∫ v, f v := integral_scale μ z hh f

theorem profile_distance (μ : Measure (Space d)) (z : Space d) (hh : 0 < h) (f g : Space d → ℝ) :
    (∫ x, |profile μ z h f x - profile μ z h g x|) = ∫ v, |f v - g v| := by
  simp only [profile,← mul_sub,abs_mul,abs_of_pos (jac_pos μ hh)]
  exact integral_scale μ z hh (fun v => |f v-g v|)

theorem profile_pair (μ : Measure (Space d)) (z : Space d) (hh : 0 < h)
    (hf : Density f) (φ : Space d → ℝ) :
    (∫ x, profile μ z h f x * φ x) = pairing (densityMeasure f) (φ ∘ toAtom μ z h) := by
  rw [pairing,hf.integral_formula,← integral_scale μ z hh (fun v => f v * (φ ∘ toAtom μ z h) v)]
  simp only [profile,Function.comp_apply,to_from μ z hh,mul_assoc]

namespace Cloud
variable (A : Cloud ι d) (i : ι)

def piece (A : Cloud ι d) (i : ι) (h : ℝ) (f : Space d → ℝ) :=
  (A.region h i).indicator (profile A.start (A.z i) h f)

theorem piece_density (hh : 0 < h) (hf : Density f) : Density (A.piece i h f) := by
  have hp := profile_density A.start (A.z i) hh hf
  exact ⟨hp.integrable.indicator (A.region_meas h i),indicator_nonneg (fun x _ => hp.nonneg x)⟩

theorem piece_bound (hh : 0 < h) (hf : Density f) (x : Space d) :
    A.piece i h f x ≤ profile A.start (A.z i) h f x := by
  by_cases hx : x ∈ A.region h i
  · rw [piece,indicator_of_mem hx]
  rw [piece,indicator_of_notMem hx]
  exact (profile_density _ _ hh hf).nonneg x

def localTest (A : Cloud ι d) (i : ι) (h : ℝ) (φ : Space d → ℝ) :=
  (A.cell h i).indicator (φ ∘ toAtom A.start (A.z i) h)

theorem localTest_from (hh : 0 < h) (f φ : Space d → ℝ) (x : Space d) :
    A.piece i h f x * φ x =
    jac A.start h * (f (fromAtom A.start (A.z i) h x) *
      A.localTest i h φ (fromAtom A.start (A.z i) h x)) := by
  by_cases hx : x ∈ A.region h i
  · rw [piece,indicator_of_mem hx,localTest,indicator_of_mem
      (show fromAtom A.start (A.z i) h x ∈ A.cell h i from hx),Function.comp_apply,
      to_from _ _ hh,profile,mul_assoc]
  rw [piece,indicator_of_notMem hx,localTest,indicator_of_notMem
    (show fromAtom A.start (A.z i) h x ∉ A.cell h i from hx),zero_mul,mul_zero,mul_zero]

theorem piece_pair (hh : 0 < h) (hf : Density f) (φ : Space d → ℝ) :
    (∫ x, A.piece i h f x * φ x) = pairing (densityMeasure f) (A.localTest i h φ) := by
  simp_rw [A.localTest_from i hh]
  rw [pairing,hf.integral_formula]
  exact integral_scale _ _ hh (fun v => f v * A.localTest i h φ v)

theorem piece_integrable (hh : 0 < h) (hf : Density f)
    (hi : Integrable (A.localTest i h φ) (densityMeasure f)) :
    Integrable (fun x => A.piece i h f x * φ x) := by
  simp_rw [A.localTest_from i hh]
  exact integrable_scale A.start (A.z i) hh (f := fun v => f v * A.localTest i h φ v)
    ((hf.integrable_iff (F := A.localTest i h φ)).mp hi)

theorem profile_weak [NeZero d] {F : ℝ → Space d → ℝ}
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), Density (F h) ∧ densityMeasure (F h) = A.combined h)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Tendsto (fun h => ∫ x, profile A.start (A.z i) h (F h) x * φ x)
      (𝓝[>] (0:ℝ)) (𝓝 (A.p i * pairing (localLaw A.start (A.z i) 0) φ)) := by
  apply (A.weak_profile i hφ hc).congr'
  filter_upwards [hs,self_mem_nhdsWithin] with h hf hh
  rw [profile_pair _ _ (show 0 < h from hh) hf.1,hf.2]

end Cloud

end
end Landau.Velocity.Atom
