module
public import Sharp.TangentModel28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {g : Ω → ℝ} {f : ℕ → Ω → ℝ}

/-- Mean square convergence, with integrability needed only eventually. -/
def MeanSquare (P : Measure Ω) (f : ℕ → Ω → ℝ) (g : Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    Integrable (fun w => (g w - f n w)^2) P ∧ (∫ w, (g w - f n w)^2 ∂P) < ε

theorem MeanSquare.in_measure (h : MeanSquare P f g) :
    TendstoInMeasure P f atTop g := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    lt_of_lt_of_le ha measureReal_nonneg,fun b hb => ?_⟩
  filter_upwards [h (ε^2*b) (by positivity)] with n hn
  have hset : {w | ε ≤ ‖f n w - g w‖} = {w | ε^2 ≤ (g w - f n w)^2} := by
    ext w
    simp only [Set.mem_ofPred_eq,Real.norm_eq_abs,← abs_sub_comm (g w)]
    rw [← sq_abs (g w-f n w)]
    exact (sq_le_sq₀ hε.le (abs_nonneg _)).symm
  rw [hset,← mul_lt_mul_iff_right₀ (sq_pos_of_pos hε)]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (fun w => sq_nonneg _))
    hn.1 (ε^2)).trans_lt hn.2

omit [IsFiniteMeasure P] in
theorem meanSquare_of_coord {V : Ω → Space d} {U : ℕ → Ω → Space d}
    {i : Fin d} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        Integrable (fun w => r2 (V w - U n w)) P ∧ (∫ w, r2 (V w - U n w) ∂P) < ε)
    (hg : Measurable g) (hf : ∀ n, Measurable (f n))
    (he : ∀ n, ∀ᵐ w ∂P, g w - f n w = V w i - U n w i) : MeanSquare P f g := by
  intro ε hε
  filter_upwards [h ε hε] with n hn
  have hle : ∀ᵐ w ∂P, (g w - f n w)^2 ≤ r2 (V w - U n w) := by
    filter_upwards [he n] with w hw
    rw [hw]
    exact Finset.single_le_sum (f := fun k => ((V w - U n w) k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have hi : Integrable (fun w => (g w - f n w)^2) P := by
    refine hn.1.mono' (by fun_prop) ?_
    filter_upwards [hle] with w hw
    rwa [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  exact ⟨hi,(integral_mono_ae hi hn.1 hle).trans_lt hn.2⟩

theorem MeanSquare.constant {f g : Ω → ℝ} (h : MeanSquare P (fun _ => f) g) :
    g =ᵐ[P] f := by
  obtain ⟨u,_,hu⟩ := h.in_measure.exists_seq_tendsto_ae
  filter_upwards [hu] with w hw
  exact tendsto_nhds_unique hw tendsto_const_nhds

end Tangent

end
end Landau.Sharp
