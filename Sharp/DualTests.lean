module
public import Sharp.Remaining
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {c : Channel d} {U : Channel d → Space d → ℝ} {f g : Space d → ℝ}

abbrev BTest (d : ℕ) := BoundedContinuousFunction (Space d) ℝ

/-- A distribution-free test for one score. In particular every
Gaussian kernel paired with its channel derivative is such a test. -/
def Tests (c : Channel d) (f g : BTest d) : Prop :=
  ∀ (P : Measure (Space d)) [IsProbabilityMeasure P] (S : Channel d → Space d → ℝ),
    WeakScores P id S → (∫ x, f x * S c x ∂P) = ∫ x, g x ∂P

theorem test_mem (μ : Measure (Space d)) [IsProbabilityMeasure μ] (f : BTest d) :
    MemLp f 2 μ :=
  MemLp.of_bound f.continuous.aestronglyMeasurable ‖f‖
    (ae_of_all _ fun x => f.norm_coe_le_norm x)

theorem kernel_tests (c : Channel d) (n : ℕ) (x : Space d) :
    ∃ f g : BTest d, Tests c f g ∧
      (f : Space d → ℝ) = kernel (regR n) (regS n) x ∧
      (g : Space d → ℝ) = X c (kernel (regR n) (regS n) x) := by
  have h := Translated.kernel_test x (rescaling_reg n).1 (rescaling_reg n).2.1
  have h₁ : Translated x (regR n) (X c (kernel (regR n) (regS n) x)) := by
    rcases c with i|⟨i,j⟩
    · exact h.partialD i
    exact h.spin i j
  obtain ⟨C,_,hc⟩ := h.bounded
  obtain ⟨B,_,hb⟩ := h₁.bounded
  exact ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ h.smooth.continuous C hc,
    BoundedContinuousFunction.ofNormedAddCommGroup _ h₁.smooth.continuous B hb,
    fun _ _ _ hs => (hs c).2 n x,rfl,rfl⟩

def testSpace (μ : Measure (Space d)) (c : Channel d) :
    Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {v | ∃ f g : BTest d, Tests c f g ∧ v =ᵐ[μ] (f : Space d → ℝ)}
  zero_mem' := by
    refine ⟨0,0,?_,Lp.coeFn_zero _ _ _⟩
    intro P _ S _
    simp
  add_mem' := by
    rintro v w ⟨f,g,hf,hv⟩ ⟨p,q,hp,hw⟩
    refine ⟨f+p,g+q,?_,?_⟩
    · intro P _ S hs
      change (∫ x, (f x + p x)*S c x ∂P) = ∫ x, g x + q x ∂P
      simp_rw [add_mul]
      have hi (k : BTest d) : Integrable (fun x => k x * S c x) P :=
        (test_mem P k).integrable_mul (hs c).1
      rw [integral_add (hi f) (hi p),integral_add (g.integrable _) (q.integrable _),
        hf P S hs,hp P S hs]
    filter_upwards [Lp.coeFn_add v w,hv,hw] with x ha hb hc
    rw [ha,Pi.add_apply,hb,hc]
    rfl
  smul_mem' := by
    rintro a v ⟨f,g,hf,hv⟩
    refine ⟨a • f,a • g,?_,?_⟩
    · intro P _ S hs
      change (∫ x, a * f x * S c x ∂P) = ∫ x, a * g x ∂P
      simp_rw [mul_assoc a]
      rw [integral_const_mul,integral_const_mul,hf P S hs]
    filter_upwards [Lp.coeFn_smul a v,hv] with x ha hb
    rw [ha,Pi.smul_apply,hb]
    rfl

#print axioms kernel_tests
#print axioms testSpace
end
end Landau.Sharp
