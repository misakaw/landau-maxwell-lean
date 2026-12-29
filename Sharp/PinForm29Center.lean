module
public import Sharp.PinForm29Spread
public import Sharp.TangentSpectral28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace PinForm
variable {d : ℕ}

open ProbabilityTheory
open scoped NNReal Matrix BigOperators
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {q : ℕ}
  {B : Fin q → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {o : Ω}
  {z u w : Space q} {a b c t : ℝ}
variable (E : Ensemble Ω q)
open Landau.Velocity.Walk Landau.Velocity.Atom

theorem exists_ensemble (hq : 0 < q) :
    Nonempty (Ensemble (Records (q+1)) q) := by
  obtain ⟨B,P,hp,hb,hi,_⟩ :=
    Tangent.path_identification hq (le_refl (0:ℝ)) (0 : Fin (q+1)) 0
  exact ⟨⟨P,B,hp,hb,hi⟩⟩

def linearPin (z : Space q) (o : Ω) :=
  z ⬝ᵥ (fun i => meanPin (E.sample i) o : Space q)

theorem centered_of_average
    (h : ∀ z, MemLp (linearPin E z) 2 E.law ∧
      (∫ o, linearPin E z o ∂E.law) = 0 ∧
      (∫ o, (linearPin E z o)^2 ∂E.law) = r2 z/45) :
    Centered E := by
  intro z
  obtain ⟨hi,h₁,h₂⟩ := h z
  have he : (fun o => z ⬝ᵥ vector E o) =ᵐ[E.law]
      (fun o => (2*Real.sqrt 2)*linearPin E z o) := by
    filter_upwards [vector_eq E] with o ho
    simp only [ho,dotProduct_smul,smul_eq_mul,linearPin]
  refine ⟨MemLp.ae_eq he.symm (hi.const_mul (2*Real.sqrt 2)),?_,?_⟩
  · rw [integral_congr_ae he,integral_const_mul,h₁,mul_zero]
  have hs : (fun o => (z ⬝ᵥ vector E o)^2) =ᵐ[E.law]
      (fun o => (2*Real.sqrt 2)^2*(linearPin E z o)^2) := by
    filter_upwards [he] with o ho
    rw [ho,mul_pow]
  rw [integral_congr_ae hs,integral_const_mul,h₂,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

#print axioms exists_ensemble
#print axioms centered_of_average

end PinForm
end
end Landau.Sharp
