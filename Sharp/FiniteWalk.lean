module
public import Sharp.ScaledDual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} [NeZero d] {μ : Measure (Space d)} {t δ : ℝ}

/-- Backward expectation computed with finitely many jumps and uniform
averages over the signed coordinate and ordered rotation fields. -/
def backward (S : System d) (δ : ℝ) : ℕ → (Space d → ℝ) → Space d → ℝ
  | 0, f => f
  | k+1, f => backward S δ k (S.average δ (k*δ) f)

theorem backward_law (S : System d) [IsProbabilityMeasure μ] (k : ℕ)
    {f : Space d → ℝ} {B : ℝ} (hf : Continuous f) (hb : ∀ x, ‖f x‖ ≤ B) :
    pairing (S.law μ δ k) f = ∫ z, backward S δ k f z ∂μ := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [S.test_step hf hb,backward]
    exact ih (S.average_continuous _ _ hf) (S.average_le _ _ hb)

def walkValue (μ : Measure (Space d)) (t : ℝ) (f : BTest d) (n : ℕ) : ℝ :=
  ∫ z, backward (physical μ) (mesh 1 n) (tick n t) f z ∂μ

theorem walk_limit (E : Experiment d) [IsProbabilityMeasure μ] (t : ℝ) (f : BTest d) :
    Tendsto (walkValue μ t f) refineNat (𝓝 (∫ y, f y ∂E.pathLaw μ t)) := by
  let ha := physical_affine μ
  have hf := f.continuous
  have hb : ∀ x, ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm
  have hi : Integrable (fun p => f (E.flow ha t p)) (E.P.prod μ) :=
    (integrable_const ‖f‖).mono' (hf.measurable.comp (E.flow_meas ha t)).aestronglyMeasurable
      (ae_of_all _ fun _ => hb _)
  have hh := E.convergence (frame_test ha μ t hf hb) (C := ‖f‖) (by
    intro r
    simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun z => f (evalFrame (ha.readFrame t r) z)) (ae_of_all _ fun z => hb _))
  rw [Experiment.pathLaw,Experiment.velocity,integral_map (E.flow_meas ha t).aemeasurable
    hf.aestronglyMeasurable,integral_prod _ hi]
  refine hh.congr fun n => ?_
  simp_rw [ha.frame_sample]
  rw [(physical μ).sample_test _ _ hf hb,backward_law _ _ hf hb]
  rfl

#print axioms backward_law
#print axioms walk_limit

end
end Landau.Sharp
