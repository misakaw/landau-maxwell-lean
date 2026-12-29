module
public import Sharp.TriPulse28Step
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

def shape (δ η : ℝ) : V := ![δ-1,(1-δ)/2-η,(1-δ)/2+η]

def Aligned (μ : Measure V) (δ η : ℝ) : Prop :=
  ∀ i, diffusivity μ i = 1 + shape δ η i

theorem aligned_of_diagonal {μ : Measure V}
    (h₀ : diagonal μ 0 = 3-2*δ) (h₁ : diagonal μ 1 = δ+2*η)
    (h₂ : diagonal μ 2 = δ-2*η) : Aligned μ δ η := by
  intro i
  fin_cases i <;> norm_num [diffusivity,h₀,h₁,h₂,order,shape] <;> ring

def skew (δ η : ℝ) (k : V) := ∑ i, shape δ η i * k i^2

def noise (δ η q h : ℝ) (k : V) :=
  -(factor h * r2 k + injection q h * skew δ η k)/2

theorem thermal (t : ℝ) : thermalFactor 3 t = (Real.exp (-t/2))^12 := by
  rw [thermalFactor,relaxationRate,order,← Real.exp_natCast_mul]
  congr 1
  push_cast
  ring

theorem noise_zero {μ : Measure V} (ha : Aligned μ δ η) (t : ℝ) (k : V) :
    noise δ η (Real.exp (-t/2)) 0 k = -2 * ∑ i, prescribed μ t i * k i^2 := by
  have he : ∑ i, prescribed μ t i * k i^2 =
      r2 k + (Real.exp (-t/2))^12 * skew δ η k := by
    simp only [r2,skew,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [prescribed,ha,thermal]; ring
  rw [he]
  unfold noise injection rho factor
  ring

theorem noise_step (δ η q h : ℝ) (k : V) :
    h * noise δ η q h k = -((1-rho h^2)*r2 k + forcing q h*skew δ η k)/2 := by
  have he : h*factor h = 1-rho h^2 := by unfold factor rho; ring
  have hi : h*injection q h = forcing q h := injection_step _ _
  rw [noise,← he,← hi]
  ring

theorem skew_lower (hd : δ ∈ Icc (0:ℝ) (1/200)) (he : |η| ≤ δ/2) (k : V) :
    -r2 k ≤ skew δ η k := by
  rw [r2,skew,← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx : -1 ≤ shape δ η i := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp he
    fin_cases i <;> norm_num [shape] <;> linarith only [hd.1,hd.2,h₁,h₂]
  simpa only [neg_one_mul] using mul_le_mul_of_nonneg_right hx (sq_nonneg (k i))

theorem noise_nonpos (hq : q ∈ Ioc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hd : δ ∈ Icc (0:ℝ) (1/200)) (he : |η| ≤ δ/2) (k : V) :
    h * noise δ η q h k ≤ 0 := by
  rw [noise_step]
  linarith only [mul_le_mul_of_nonneg_right (forcing_le hq hh) (r2_nonneg k),
    mul_le_mul_of_nonneg_left (skew_lower hd he k) (forcing_nonneg q hh)]

#print axioms noise_nonpos
#print axioms noise_zero

end TriPulse
end
end Landau.Sharp
