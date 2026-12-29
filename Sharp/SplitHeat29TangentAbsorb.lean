module
public import Sharp.SplitHeat29TangentBook
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

theorem paid {I D J P S : ℝ}
    (ht : 0 < t) (hδ : 0 ≤ δ) (hs : 0 < S) (hu : S ≤ 2*t)
    (hi : 1/6 ≤ S^2*I) (hd : D ≤ 1/4*(δ*S*I)) (hj : J ≤ 1/100*(δ/t))
    (hp : P ≤ 1/100/t) :
    δ*(P+1/100/t) - 2*δ*t*I + D + J + 1/32*(δ/t) ≤ 0 := by
  have hI : 0 ≤ I := nonneg_of_mul_nonneg_right
    (le_trans (by norm_num) hi) (sq_pos_of_pos hs)
  have h₁ : 1/6 ≤ (2*t)^2*I :=
    hi.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le hu 2) hI)
  have h₂ : δ/t ≤ 24*δ*t*I := by
    rw [div_le_iff₀ ht]
    linarith only [mul_le_mul_of_nonneg_left h₁ hδ]
  have h₃ : D ≤ 1/2*δ*t*I := by
    linarith only [hd,mul_le_mul_of_nonneg_right hu (mul_nonneg hδ hI)]
  have h₄ : δ*P ≤ 1/100*(δ/t) :=
    (mul_le_mul_of_nonneg_left hp hδ).trans_eq (by ring)
  rw [mul_add,show δ*(1/100/t) = 1/100*(δ/t) by ring]
  linarith only [h₄,h₃,h₂,hj,div_nonneg hδ ht.le]

open Orbit (totalSpin)

def SpinBound (d : ℕ) [NeZero d] (t : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (B : Cloud ι d), Standard B.start →
    ∀ k : Fin d, (∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k) →
      diffusivity B.start k ≤ scale t →
        Orbit.clock.u t*totalSpin B (tagLogKernel B 0 t) k ≤
          1/100*(diffusivity B.start k/t)

def EntropyBound (d : ℕ) [NeZero d] (t : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (B : Cloud ι d), Standard B.start →
    ∀ k : Fin d, (∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k) →
      diffusivity B.start k ≤ scale t →
        deriv (Shift.cloudEnergy B k t) 1 ≤ 1/4*
          (diffusivity B.start k * scale t * tagInfo B (tagLogKernel B 0 t) k)

theorem entropy [NeZero d] (hd : 2 ≤ d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), EntropyBound d t := by
  filter_upwards [Shift.absorbed.{0} hd (by norm_num : (0:ℝ) < 1/4)
    (zero_le_one : (0:ℝ) ≤ 1)] with t ht
  intro ι _ A hs k hk hδ
  exact (ht ι A hs k hk (by rw [one_mul];exact hδ)).2

#print axioms paid
#print axioms entropy

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
