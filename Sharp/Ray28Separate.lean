module
public import Sharp.Energy28Core
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Ray

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y V : Ω → ℝ} {F G : ℝ → Ω → ℝ}

def RichMoments (P : Measure Ω) (Y : Ω → ℝ) :=
  ∀ n : ℕ, MemLp (fun w => (Y w)^n) 2 P

theorem RichMoments.mul (h : RichMoments P Y) (hv : RichMoments P V) :
    RichMoments P (fun w => Y w * V w) := by
  intro n
  simp only [mul_pow]
  apply (memLp_two_iff_integrable_sq ((h n).aestronglyMeasurable.mul
    (hv n).aestronglyMeasurable)).mpr
  have hm : Integrable (fun w => (Y w)^(n*2) * (V w)^(n*2)) P :=
    (h (n*2)).integrable_mul (hv (n*2))
  simpa only [Pi.mul_apply,mul_pow,← pow_mul] using hm

theorem RichMoments.int [IsFiniteMeasure P] (h : RichMoments P Y) : Integrable Y P := by
  simpa using (h 1).integrable (by norm_num)

inductive Separable (P : Measure Ω) : (ℝ → Ω → ℝ) → Prop
  | pure {u : ℝ → ℝ} {g : Ω → ℝ} :
      Differentiable ℝ u → RichMoments P g → Separable P (fun s w => u s * g w)
  | add {F G : ℝ → Ω → ℝ} :
      Separable P F → Separable P G → Separable P (fun s w => F s w + G s w)

theorem Separable.mul (h : Separable P F) (hg : Separable P G) :
    Separable P (fun s w => F s w * G s w) := by
  induction h with
  | add _ _ h₁ h₂ => simpa only [add_mul] using h₁.add h₂
  | @pure u g hu h =>
    induction hg with
    | add _ _ h₁ h₂ => simpa only [mul_add] using h₁.add h₂
    | @pure v f hv hf =>
      have he : (fun (s : ℝ) (w : Ω) => u s*g w*(v s*f w)) =
          fun s w => u s*v s*(g w*f w) := by funext s w; ring
      rw [he]
      exact Separable.pure (hu.mul hv) (h.mul hf)

theorem Separable.paired [IsFiniteMeasure P] (h : Separable P F) (a : ℝ) :
    (∀ t, Integrable (F t) P) ∧
      ∃ B : Ω → ℝ, Integrable B P ∧ (∀ w, HasDerivAt (fun t => F t w) (B w) a) ∧
        HasDerivAt (fun t => ∫ w, F t w ∂P) (∫ w, B w ∂P) a := by
  induction h with
  | @pure u g hu hg =>
    refine ⟨fun t => hg.int.const_mul _,fun w => deriv u a * g w,hg.int.const_mul _,
      fun w => (hu a).hasDerivAt.mul_const (g w),?_⟩
    simp only [integral_const_mul]
    exact (hu a).hasDerivAt.mul_const _
  | add _ _ h₁ h₂ =>
    obtain ⟨hi,B,hb,hd,h⟩ := h₁
    obtain ⟨hj,E,he,hf,h'⟩ := h₂
    refine ⟨fun t => (hi t).add (hj t),fun w => B w+E w,hb.add he,
      fun w => (hd w).add (hf w),?_⟩
    simp only [integral_add hb he,fun t => integral_add (hi t) (hj t)]
    exact h.add h'

#print axioms Separable.paired

end Ray

end Dual

end
end Landau.Sharp
