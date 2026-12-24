module

public import Landau.Normalized
public import Landau.WellPosedSimilarity
public import Landau.Maxwellian
public import Landau.MeasureRegularity

@[expose] public section

/-!
# Principal axes for arbitrary centered probability measures

The normalized assumptions concern only mass, mean and total energy.
The orthogonal map is found from the initial measure alone. Its Jacobian
is identified by testing the change of variables on a standard Gaussian.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

theorem Normalized.center (h : Normalized μ) : Principal.center μ = 0 := by
  ext i
  rw [Principal.center,h.centered,zero_div]
  rfl

theorem Normalized.axes (h : Normalized μ) :
    ∃ P : Similarity d, P.offset = 0 ∧ P.factor = 1 ∧ Standard (P.image 1 μ) := by
  let _ := h.prob
  have hm : 0 < mass μ := h.mass_one.symm ▸ zero_lt_one
  obtain ⟨R,hR⟩ := Principal.diagonal_frame _ (Principal.symmetric μ (Principal.center μ))
  let P := Principal.change R (Principal.center μ) (show (0:ℝ)<1 from zero_lt_one)
  have h₂ := P.image_second 1 h.toSecondMoments
  refine ⟨P,?_,?_,h₂,?_,?_,?_,?_⟩
  · simp [P,Principal.change,h.center]
  · simp [P,Principal.change]
  · constructor
    rw [P.image_univ]
    simp
  · intro i
    rw [firstMoment,P.image_integral zero_lt_one,one_mul]
    exact Principal.changed_first h.toSecondMoments R hm zero_lt_one i
  · intro i j hij
    rw [rawMoment,P.image_integral zero_lt_one]
    unfold P
    rw [Principal.changed_second _ h.toSecondMoments R zero_lt_one i j,hR i j hij,mul_zero,mul_zero]
  rw [← h₂.total.value,P.image_integral zero_lt_one]
  simp only [P,Principal.square_change,h.center,sub_zero,one_pow,one_mul,h.energy]

theorem Normalized.wellPosed (h : Normalized μ) (hd : 2 ≤ d) : WellPosed μ := by
  obtain ⟨P,_,_,hs⟩ := h.axes
  exact P.pullback zero_lt_one (hs.wellPosed hd)

theorem Similarity.unit_jac {P : Similarity d} (hp : P.factor = 1) : P.jac = 1 := by
  have hh := congrFun (P.density_gauss zero_lt_one) (P.act 0)
  rw [P.density_act,one_mul,hp,Similarity.act,map_zero,zero_add,sub_self] at hh
  exact mul_right_cancel₀ (gauss_pos 0 zero_lt_one).ne' hh

variable {ρ σ : Space d → ℝ}

theorem Density.canonical_ae (h : Density ρ) (he : μ = densityMeasure ρ) :
    canonicalDensity μ =ᵐ[volume] ρ := by
  rw [he]
  filter_upwards [volume.rnDeriv_withDensity₀ h.integrable.aemeasurable.ennreal_ofReal] with x hx
  exact (congrArg ENNReal.toReal hx).trans (ENNReal.toReal_ofReal (h.nonneg x))

theorem Density.ae_unique (h : Density ρ) (k : Density σ)
    (he : densityMeasure ρ = densityMeasure σ) : ρ =ᵐ[volume] σ :=
  (h.canonical_ae rfl).symm.trans (k.canonical_ae he)

theorem Density.canonical_of_eq (h : Density ρ) (he : μ = densityMeasure ρ) :
    Density (canonicalDensity μ) ∧ μ = densityMeasure (canonicalDensity μ) := by
  rw [he]
  let _ := h.finite
  exact canonical_density (density_ac ρ)

end
end Landau.Velocity
