module
public import Sharp.Poly28Local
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

variable {M N p q : Space d} {L : Fin d → Space d} {u c : ℝ}

def driftBill (M q T : Space d) := ∑ i, (q i * M i + ((1/order d)*others q i-2*q i)*T i)

def bill (L : Fin d → Space d) (M N p : Space d) (c u : ℝ) (T : Space d) :=
  cost L M N p c u T + 2*u*driftBill M (force L p c) T

def vSq (x : Space d) : Space d := fun i => x i ^ 2

theorem affine_integral [IsProbabilityMeasure μ] (hs : SecondMoments μ) (a b : Space d) :
    Integrable (fun x => ∑ i, (a i + b i * vSq x i)) μ ∧
    (∫ x, ∑ i, (a i + b i * vSq x i) ∂μ) = ∑ i, (a i + b i*diagonal μ i) := by
  have h (i : Fin d) : Integrable (fun x : Space d => vSq x i) μ := (hs.velocity i).integrable_sq
  have hi (i : Fin d) (_ : i ∈ Finset.univ) :
      Integrable (fun x => a i + b i * vSq x i) μ :=
    (integrable_const _).add ((h i).const_mul _)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (integrable_const _) ((h i).const_mul _),integral_const_mul]
  simp [Velocity.diagonal,rawMoment,vSq,pow_two]

theorem bill_integral [IsProbabilityMeasure μ] (hs : SecondMoments μ)
    (L : Fin d → Space d) (M N p : Space d) (c u : ℝ) :
    Integrable (fun x => bill L M N p c u (vSq x)) μ ∧
    (∫ x, bill L M N p c u (vSq x) ∂μ) = bill L M N p c u (diagonal μ) := by
  let q := force L p c
  have h := affine_integral hs (fun i => p i*(c*M i+u*N i)^2/(2*M i))
    (fun i => (1/order d)*c^2/2*rowSq L p i)
  have g := affine_integral hs (fun i => q i*M i) (fun i => (1/order d)*others q i-2*q i)
  refine ⟨h.1.add (g.1.const_mul _),?_⟩
  unfold bill cost driftBill
  rw [integral_add h.1 (g.1.const_mul (2*u)),integral_const_mul,h.2]
  exact congrArg (fun z => cost L M N p c u (diagonal μ) + 2*u*z) g.2

theorem driftBill_alt (M q T : Space d) :
    driftBill M q T = ∑ i, q i*(M i-2*T i+(1/order d)*others T i) := by
  have he : (∑ i, others q i * T i) = ∑ i, q i * others T i := by
    unfold others
    simp only [sub_mul,mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
  have hh (i : Fin d) : q i*M i + ((1/order d)*others q i-2*q i)*T i =
      q i*(M i-2*T i) + (1/order d)*(others q i*T i) := by ring
  have hk (i : Fin d) : q i*(M i-2*T i+(1/order d)*others T i) =
      q i*(M i-2*T i) + (1/order d)*(q i*others T i) := by ring
  simp only [driftBill,hh,hk,Finset.sum_add_distrib,← Finset.mul_sum,he]

#print axioms bill_integral
#print axioms driftBill_alt

end Dual

end
end Landau.Sharp
