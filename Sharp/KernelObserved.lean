module
public import Sharp.Displacement
public import Sharp.KernelSpan
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open Landau.Dynamics
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {ν : Curve d} {r s a b t : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y Z : Ω → Space d}

variable {U : Channel d → Ω → ℝ} {V : Ω → Space d}

variable {μ : Measure (Space d)} {c : Channel d} {f g : BTest d}

theorem kernel_observed (hy : MeasurePreserving Y P μ)
    (hu : WeakScores P Y U) (hk : KernelPair c f g) :
    (∫ ω, f (Y ω) * U c ω ∂P) = ∫ ω, g (Y ω) ∂P := by
  have : IsProbabilityMeasure μ := by
    constructor
    rw [← hy.map_eq,Measure.map_apply hy.measurable MeasurableSet.univ,preimage_univ,measure_univ]
  induction hk with
  | basic n x f g hf hg =>
    simp_rw [hf,hg]
    exact (hu c).2 n x
  | zero => simp
  | @add f g p q _ _ hf hp =>
    change (∫ ω, (f (Y ω)+p (Y ω))*U c ω ∂P) = ∫ ω, g (Y ω)+q (Y ω) ∂P
    simp_rw [add_mul]
    have hi (k : BTest d) : Integrable (fun ω => k (Y ω) * U c ω) P :=
      ((test_mem μ k).comp_measurePreserving hy).integrable_mul (hu c).1
    have hj (k : BTest d) : Integrable (fun ω => k (Y ω)) P :=
      ((test_mem μ k).comp_measurePreserving hy).integrable (by norm_num)
    rw [integral_add (hi f) (hi p),integral_add (hj g) (hj q),hf,hp]
  | @smul a f g _ hf =>
    change (∫ ω, a * f (Y ω) * U c ω ∂P) = ∫ ω, a * g (Y ω) ∂P
    simp_rw [mul_assoc a]
    rw [integral_const_mul,integral_const_mul,hf]

/-- Subtract a nonlinear observable from the velocity before the
linear projection. Its weak derivative is known from kernel tests. -/
theorem corrected_work (hy : MeasurePreserving Y P μ) (hu : WeakScores P Y U)
    {i : Fin d} (hk : KernelPair (.inl i) f g)
    (hm : MemLp (fun ω => V ω i) 2 P) :
    (∫ ω, U (.inl i) ω * V ω i ∂P) =
      (∫ ω, g (Y ω) ∂P) + ∫ ω, U (.inl i) ω * (V ω i-f (Y ω)) ∂P := by
  have : IsProbabilityMeasure μ := by
    constructor
    rw [← hy.map_eq,Measure.map_apply hy.measurable MeasurableSet.univ,preimage_univ,measure_univ]
  have hw : Integrable (fun ω => U (.inl i) ω * V ω i) P := (hu _).1.integrable_mul hm
  have hf : Integrable (fun ω => U (.inl i) ω * f (Y ω)) P :=
    (hu _).1.integrable_mul ((test_mem μ f).comp_measurePreserving hy)
  simp_rw [mul_sub]
  rw [integral_sub hw hf,← kernel_observed hy hu hk]
  simp_rw [mul_comm (f _)]
  ring

end
end Landau.Sharp
