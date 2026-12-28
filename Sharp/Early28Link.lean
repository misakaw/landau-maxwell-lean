module
public import Sharp.Early28Ready
public import Sharp.ShiftAbsorbed28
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

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

open Landau.Velocity.Walk

def Entropy (t : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (A : Cloud ι 3), Standard A.start →
    ∀ k : Fin 3, (∀ i, Velocity.diagonal A.start i ≤ Velocity.diagonal A.start k) →
    diffusivity A.start k ≤ scale t →
    deriv (Shift.cloudEnergy A k t) 1 ≤
      1/1000 * (diffusivity A.start k * scale t * tagInfo A (tagLogKernel A 0 t) k)

theorem entropy : ∀ᶠ t in 𝓝[>] (0:ℝ), Entropy t := by
  filter_upwards [Shift.absorbed.{0} h3 (by norm_num : (0:ℝ) < 1/1000)
    (zero_le_one : (0:ℝ) ≤ 1)] with t ht
  intro ι _ A hs k hk hd
  exact (ht ι A hs k hk (by rw [one_mul];exact hd)).2

theorem shift_sum (k : Fin 3) (δ t : ℝ) (I : Space 3) :
    ∑ i, shift k δ t i * I i = 1/1000*(δ*scale t*I k) := by
  rw [Finset.sum_eq_single k]
  · simp [shift,axis,mul_assoc]
  · exact fun i _ hi => by simp [shift,axis,hi]
  simp

theorem cloud {ι : Type} [Fintype ι] {A : Cloud ι 3} {ν : Curve 3}
    (hv : MomentFlow ν) (he : ν 0 = A.start)
    (hk : ∀ m, Velocity.diagonal A.start m ≤ Velocity.diagonal A.start k)
    (hd : ∀ i, 0 < diffusivity A.start i)
    (ht : 0 < t) (hs : Entropy t) (hc : Certificate A.start k t) :
    ScaledD ν t ≤ 4 := by
  have hn : Standard A.start := he ▸ hv.normal 0 le_rfl
  have h₀ : MinDiffusion A.start 0 := ⟨le_rfl,zero_le_one,fun i => (hd i).le⟩
  have hp := hd k
  have hm := compare hn hk hd hc.narrow ht hc.short
    (pH_pos hp.le ht) (pC_pos hp.le ht) hc.pointwise
  have hu : 2*Axial.timeX t*dissipationAt ν t ≤ left A.start k t := by
    refine hm.estimate (Clock.valid_basic _) (valid _ _ _ _ _) hv he ht hk h₀
      (weight_pos hp.le ht k) (axis_level _ _ _) (Or.inl (hc.short.trans (by norm_num)))
      ?_ (info_weight hp.le ht k)
    simp only [shift_sum,heat,show (2:ℝ)*(1/2) = 1 by norm_num,one_mul]
    exact hs ι A hn k hk hc.relative
  have hh := Delta.scale_bound ht (Axial.timeX_pos ht) (hu.trans hc.cost)
  norm_num at hh
  exact hh

#print axioms entropy
#print axioms cloud

end Early

end Dual

end
end Landau.Sharp
