module

public import SemanticAudit.Source
public import Landau.PaperStatement
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! Two-way comparison of the test equation and every input condition of Definition 2.2. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

theorem length_eq (x : V d) : lengthSq x = Paper.radiusSq x := by
  simp only [lengthSq, Paper.radiusSq, pow_two]

theorem entry_eq (z : V d) (i j : Fin d) : a z i j = Paper.A z i j := by
  unfold a Paper.A
  rw [length_eq]
  split <;> simp

theorem basis_eq (i : Fin d) :
    (Pi.single i (1 : ℝ) : V d) = fun j => if i = j then 1 else 0 := by
  funext j
  simp only [Pi.single_apply, eq_comm]

theorem partial_eq (i : Fin d) (φ : V d → ℝ) :
    derivAt i φ = Paper.partialD i φ := by
  unfold derivAt Paper.partialD
  rw [basis_eq]

theorem collision_eq (h φ : V d → ℝ) : integrand h φ = Paper.collision h φ := by
  funext p
  simp only [integrand, K, entry_eq, partial_eq, Paper.collision, Pi.sub_apply]

theorem timeIntegrand_eq (f : ℝ → V d → ℝ) (φ : V d → ℝ) (η : ℝ → ℝ) :
    timeIntegrand f φ η = Paper.inTime f φ η := by
  unfold timeIntegrand pairing B Paper.inTime
  simp only [collision_eq]

theorem admissible_iff : Admissible h ↔ Paper.Admissible h := by
  simp only [Admissible, Paper.Admissible, length_eq, mul_comm]

theorem energy_eq (h : V d → ℝ) :
    energy h = ∫ v, h v * Paper.radiusSq v := by
  simp only [energy, length_eq, mul_comm]

theorem joint_iff : AEMeasurable (fun p : ℝ × V d => f p.1 p.2)
    (volume.restrict (Ici (0 : ℝ) ×ˢ (univ : Set (V d)))) ↔
    AEMeasurable (Function.uncurry f) ((volume.restrict (Ici (0 : ℝ))).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  rfl

theorem bounded_iff (T : ℝ) : BddAbove ((energy ∘ f) '' Icc 0 T) ↔
    ∃ C : ℝ, ∀ t ∈ Icc 0 T, (∫ v, f t v * Paper.radiusSq v) ≤ C := by
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C, fun t ht => by rw [← energy_eq]; exact hC ⟨t, ht, rfl⟩⟩
  · rintro ⟨C,hC⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rw [Function.comp_apply, energy_eq]
    exact hC t ht

theorem weak_iff : Weak f f₀ ↔ Paper.Solution f f₀ := by
  constructor
  · intro h
    refine ⟨h.initial, fun t ht => admissible_iff.mp (h.slices t ht), joint_iff.mp h.jointly,
      fun T hT => (bounded_iff T).mp (h.locally_bounded T hT), h.continuous, ?_, ?_⟩
    · intro φ hφ hc t ht
      rw [← collision_eq]
      exact h.absolute φ hφ hc t ht
    · intro φ hφ hc η hη hk hs
      rw [← timeIntegrand_eq]
      exact h.equation φ hφ hc η ⟨hη,hk,hs⟩
  · intro h
    refine ⟨h.initial, fun t ht => admissible_iff.mpr (h.slices t ht), joint_iff.mpr h.jointly,
      fun T hT => (bounded_iff T).mpr (h.bounded T hT), h.pairing, ?_, ?_⟩
    · intro φ hφ hc t ht
      rw [collision_eq]
      exact h.absolute φ hφ hc t ht
    · rintro φ hφ hc η ⟨hη,hk,hs⟩
      rw [timeIntegrand_eq]
      exact h.equation φ hφ hc η hη hk hs

theorem Weak.input (hw : Weak f f₀) : Admissible f₀ := by
  have ho := hw.slices 0 le_rfl
  refine ⟨?_, ho.2.1.congr hw.initial, ho.2.2.congr ?_⟩
  · filter_upwards [hw.initial, ho.1] with x he hx
    rw [← he]
    exact hx
  · exact (EventuallyEq.refl _ _).mul hw.initial

end
end Article
