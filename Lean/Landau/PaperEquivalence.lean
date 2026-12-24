module

public import Landau.PaperStatement
public import Landau.Results

@[expose] public section

/-! Check the statement directly against the definitions used throughout
the proof. The two directions of solution_iff rule out adding extra
solution hypotheses. -/

namespace Landau.Paper
open MeasureTheory Set
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {d : ℕ} {f : ℝ → V d → ℝ} {ρ : V d → ℝ}

theorem admissible_iff : Admissible ρ ↔ Velocity.JQHL.Slice ρ :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2⟩,fun h => ⟨h.nonnegative,h.mass_fin,h.second_fin⟩⟩

theorem solution_iff (hd : 2 ≤ d) :
    Solution f ρ ↔ Velocity.JQHL.InitialValue f ρ := by
  constructor
  · intro h
    refine ⟨⟨hd,fun _ ht => admissible_iff.mp (h.slices _ ht),
      h.bounded,h.pairing,h.absolute,?_⟩,h.initial,h.jointly⟩
    intro φ hφ hc η hη
    have he := h.equation φ hφ hc η hη.smooth hη.compact hη.positive
    exact ⟨he.1,he.2⟩
  · intro h
    refine ⟨h.initial,fun _ ht => admissible_iff.mpr (h.slices _ ht),
      h.joint,h.bounded,h.cont,h.absolute,?_⟩
    intro φ hφ hc η hs hk hp
    have he := h.equation φ hφ hc η ⟨hs,hk,hp⟩
    exact ⟨he.integrable,he.value⟩

theorem gradient_iff (ρ : V d → ℝ) (g : V d → V d) :
    RootGradient ρ g ↔ Velocity.WeakGradient (Velocity.sqrtDensity ρ) g :=
  ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.locally,h.parts⟩⟩

theorem form_nonneg (hd : 2 ≤ d) (x a : V d) : 0 ≤ form x a := by
  exact Velocity.tensorForm_nonneg x a hd

theorem cost_eq (h : Admissible ρ) (g : V d → V d) :
    (∫⁻ v, ∫⁻ w, ENNReal.ofReal (ρ w * form (v-w) (g v))) =
      Velocity.gradientCost (Velocity.densityMeasure ρ) g := by
  apply lintegral_congr
  intro v
  have hf : Continuous (fun w => form (v-w) (g v)) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    by_cases hij : i = j <;> simp only [A,radiusSq,hij,↓reduceIte] <;> fun_prop
  have he := lintegral_withDensity_eq_lintegral_mul₀ h.2.1.aemeasurable.ennreal_ofReal
    hf.aemeasurable.ennreal_ofReal
  refine Eq.trans ?_ he.symm
  apply lintegral_congr_ae
  filter_upwards [h.1] with w hw
  exact ENNReal.ofReal_mul hw

theorem fisher_eq (h : Admissible ρ) : fisher ρ = Velocity.closedF ρ := by
  simp_rw [fisher,gradient_iff,cost_eq h]
  rfl

theorem energy_split (hd : 2 ≤ d) (h : Admissible ρ) :
    fisher ρ = production ρ + ENNReal.ofReal (d * (∫ v, ρ v)^2) := by
  rw [production,fisher_eq h]
  have hv := admissible_iff.mp h
  have hu := hv.energy_eq hd
  unfold Velocity.closedD at hu
  rw [hv.mass_eq] at hu
  exact hu

theorem production_eq (h : Admissible ρ) : production ρ = Velocity.closedD ρ := by
  rw [production,fisher_eq h,Velocity.closedD,(admissible_iff.mp h).mass_eq]

end
end Landau.Paper
