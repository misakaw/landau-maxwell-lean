module
public import Sharp.ScaledDual
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {d : ℕ} {μ : Measure (Space d)} [IsProbabilityMeasure μ]
  {c : Channel d} {U : Channel d → Space d → ℝ} {f g : Space d → ℝ}


/-- A pair built by finite linear combinations of explicit kernels and
their channel derivatives. This definition uses no unknown scores. -/
inductive KernelPair (c : Channel d) : BTest d → BTest d → Prop
  | basic (n : ℕ) (x : Space d) (f g : BTest d)
      (hf : (f : Space d → ℝ) = kernel (regR n) (regS n) x)
      (hg : (g : Space d → ℝ) = X c (kernel (regR n) (regS n) x)) : KernelPair c f g
  | zero : KernelPair c 0 0
  | add {f g p q} : KernelPair c f g → KernelPair c p q → KernelPair c (f+p) (g+q)
  | smul (a : ℝ) {f g} : KernelPair c f g → KernelPair c (a • f) (a • g)

theorem KernelPair.tests {f g : BTest d} (h : KernelPair c f g) : Tests c f g := by
  induction h with
  | basic n x f g hf hg =>
    intro P _ S hs
    simp_rw [hf,hg]
    exact (hs c).2 n x
  | zero =>
    intro P _ S _
    simp
  | @add f g p q _ _ hf hp =>
    intro P _ S hs
    change (∫ x, (f x + p x)*S c x ∂P) = ∫ x, g x + q x ∂P
    simp_rw [add_mul]
    have hi (k : BTest d) : Integrable (fun x => k x * S c x) P :=
      (test_mem P k).integrable_mul (hs c).1
    rw [integral_add (hi f) (hi p),integral_add (g.integrable _) (q.integrable _),
      hf P S hs,hp P S hs]
  | @smul a f g _ hf =>
    intro P _ S hs
    change (∫ x, a * f x * S c x ∂P) = ∫ x, a * g x ∂P
    simp_rw [mul_assoc a]
    rw [integral_const_mul,integral_const_mul,hf P S hs]

def kernelSpace (μ : Measure (Space d)) (c : Channel d) :
    Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {v | ∃ f g : BTest d, KernelPair c f g ∧ v =ᵐ[μ] (f : Space d → ℝ)}
  zero_mem' := ⟨0,0,.zero,Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro v w ⟨f,g,hf,hv⟩ ⟨p,q,hp,hw⟩
    refine ⟨f+p,g+q,.add hf hp,?_⟩
    filter_upwards [Lp.coeFn_add v w,hv,hw] with x ha hb hc
    rw [ha,Pi.add_apply,hb,hc]
    rfl
  smul_mem' := by
    rintro a v ⟨f,g,hf,hv⟩
    refine ⟨a • f,a • g,.smul a hf,?_⟩
    filter_upwards [Lp.coeFn_smul a v,hv] with x ha hb
    rw [ha,Pi.smul_apply,hb]
    rfl

#print axioms KernelPair.tests

end
end Landau.Sharp
