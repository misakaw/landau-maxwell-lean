module
public import Sharp.SplitHeat29TangentSum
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

theorem fraction_hot (k : Fin d) : Orbit.fraction k k = 0 := by
  simp [Orbit.fraction,missing,star]

theorem spread_hot (k : Fin d) (M : Space d) : Orbit.spread k M k = 0 := by
  simp [Orbit.spread,missing,star]

theorem missing_one (h : missing k i j ≠ 0) : missing k i j = 1 := by
  obtain ⟨hi,hj,hij⟩ := indices h
  simp [missing,star,off,hi,hj,hij]

theorem fraction_cold (hd : 2 ≤ d) (hi : i ≠ k) : Orbit.fraction k i = 1-beta d := by
  have hq := order_pos hd
  simp only [Orbit.fraction,missing,Finset.sum_sub_distrib,off_count,star_count,axis,ite_eq_right hi]
  unfold beta
  field_simp

theorem spread_side (hi : i ≠ k) (M : Space d) :
    Orbit.spread k M i =
      (1/order d)*(order d*M i-(∑ j ∈ Finset.univ.erase k, M j)) := by
  let f := fun j => missing k i j*(M i-M j)
  have he : (∑ j ∈ Finset.univ.erase k, f j) =
      ∑ j ∈ Finset.univ.erase k, (M i-M j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := (Finset.mem_erase.mp hj).1
    by_cases hij : i=j
    · simp [f,hij]
    simp [f,missing,star,off,hi,hj',hij]
  change (1/order d)*(∑ j, f j) = _
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ k),show f k = 0 by simp [f,missing,star],
    zero_add,he,Finset.sum_sub_distrib,side_const]

theorem spread_affine (hd : 2 ≤ d) (hs : Standard μ) (hi : i ≠ k)
    {M : Space d} {a b : ℝ} (hm : ∀ j, M j = a+b*Velocity.diagonal μ j) :
    Orbit.spread k M i = b*(Velocity.diagonal μ i-diffusivity μ k) := by
  have hq := order_pos hd
  rw [spread_side hi]
  simp_rw [hm]
  rw [Finset.sum_add_distrib,side_const,← Finset.mul_sum,side_sum hd hs]
  field_simp
  ring

#print axioms fraction_cold
#print axioms spread_affine

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
