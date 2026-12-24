module

public import Landau.CenteredMoments
public import Landau.WeakImage
public import Landau.ImageCost
public import Landau.NormalizedEndpoints

@[expose] public section

/-!
# A single fixed change of variables for a weak solution

The principal axes are those of the initial covariance. No simultaneous
diagonalization at different times is assumed here.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped Matrix ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {d : ℕ} {μ : Measure (Space d)} {ρ : Space d → ℝ} {k : ℝ}

theorem Principal.normalization [IsFiniteMeasure μ] (hd : 2 ≤ d) (h : SecondMoments μ)
    (hm : 0 < mass μ) (hs : 0 < spread μ (center μ)) :
    ∃ P : Similarity d, Standard (P.image (mass μ)⁻¹ μ) := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hk := inv_pos.mpr hm
  let b := Real.sqrt (d * mass μ / spread μ (center μ))
  have hb : 0 < b := Real.sqrt_pos.2 (div_pos (mul_pos hd' hm) hs)
  obtain ⟨R,hR⟩ := diagonal_frame _ (symmetric μ (center μ))
  let P := change R (center μ) hb
  have h₂ := P.image_second (mass μ)⁻¹ h
  refine ⟨P,h₂,?_,?_,?_,?_⟩
  · constructor
    apply (ENNReal.toReal_eq_one_iff _).mp
    change mass (P.image (mass μ)⁻¹ μ) = 1
    rw [P.image_mass hk,inv_mul_cancel₀ hm.ne']
  · intro i
    rw [firstMoment,P.image_integral hk]
    exact mul_eq_zero_of_right _ (changed_first h R hm hb i)
  · intro i j hij
    rw [rawMoment,P.image_integral hk]
    unfold P
    rw [changed_second _ h R hb i j,hR i j hij,mul_zero,mul_zero]
  · rw [← h₂.total.value,P.image_integral hk]
    unfold P
    simp_rw [square_change]
    rw [integral_const_mul]
    change (mass μ)⁻¹ * (b^2 * spread μ (center μ)) = _
    rw [show b^2 = _ from Real.sq_sqrt (div_pos (mul_pos hd' hm) hs).le]
    field_simp

theorem Density.normalization (h : Density ρ) (hd : 2 ≤ d) (h₂ : SecondMoments (densityMeasure ρ))
    (hm : 0 < mass (densityMeasure ρ)) :
    ∃ P : Similarity d, Standard (P.image (mass (densityMeasure ρ))⁻¹ (densityMeasure ρ)) := by
  let _ := h.finite
  exact Principal.normalization hd h₂ hm (Principal.spread_pos _ h₂ hd (density_ac ρ) hm)

variable {f : ℝ → Space d → ℝ}

def initialMass (f : ℝ → Space d → ℝ) := mass (densityMeasure (f 0))

def Similarity.densityFlow (P : Similarity d) (k : ℝ) (f : ℝ → Space d → ℝ) (t : ℝ) :=
  P.density k (f (k*t))

theorem Similarity.path_density (P : Similarity d) (hk : 0 < k) (f : ℝ → Space d → ℝ) :
    densityPath (P.densityFlow k f) = P.path k (densityPath f) := by
  funext t
  exact P.density_image hk _

theorem DensitySolution.transform (h : DensitySolution f) (P : Similarity d) (hk : 0 < k) :
    DensitySolution (P.densityFlow k f) where
  slices t ht := P.density_valid hk (h.slices (k*t) (mul_nonneg hk.le ht))
  weakEq := by rw [P.path_density hk]; exact h.weakEq.image_path P hk
  positive := by
    rw [Similarity.densityFlow,mul_zero,P.density_mass hk]
    exact mul_pos hk h.positive

theorem DensitySolution.normalize (h : DensitySolution f) :
    ∃ P : Similarity d, DensitySolution (P.densityFlow (initialMass f)⁻¹ f) ∧
      Standard (densityPath (P.densityFlow (initialMass f)⁻¹ f) 0) := by
  have hk : 0 < (initialMass f)⁻¹ := inv_pos.mpr h.positive
  obtain ⟨P,hp⟩ := (h.slices 0 le_rfl).normalization h.weakEq.dim
    (h.weakEq.second 0 le_rfl) h.positive
  refine ⟨P,h.transform P hk,?_⟩
  rw [P.path_density hk,Similarity.path,mul_zero]
  exact hp

theorem DensitySolution.at_scaled_time (h : DensitySolution f) (P : Similarity d)
    {t : ℝ} (ht : 0 ≤ t) :
    closedD (P.densityFlow (initialMass f)⁻¹ f (initialMass f*t)) =
      (ENNReal.ofReal (initialMass f)⁻¹)^2 * closedD (f t) := by
  have hm : 0 < initialMass f := h.positive
  rw [Similarity.densityFlow,inv_mul_cancel_left₀ hm.ne',P.closedD_image
    (inv_pos.mpr hm) (h.slices t ht)]

end
end Landau.Velocity
