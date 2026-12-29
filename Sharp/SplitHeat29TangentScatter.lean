module
public import Sharp.SplitHeat29TangentGeometry
public import Sharp.SplitHeat29TangentReference
public import Sharp.SplitHeat29TangentMask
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

theorem scatter_le (hd : 2 ≤ d) (hm : Standard μ) (k : Fin d)
    (hs : s ∈ Ioc 0 T) :
    Orbit.scatter k (prescribed μ s) (axis k (hotP d T s) (coldP d T s))
      (chordInfo μ 0 ((d:ℝ)/order d) s) (Orbit.clock.u s) ≤
      diffusivity μ k*turns d T (diffusivity μ k) s := by
  let A := 4*((Orbit.clock.u s)^2*(diffusivity μ k)^2)*coldP d T s*(1/bandClock d 0 s)
  have hp := p_pos hd hs
  have hu : 0 < bandClock d 0 s := bandClock_pos_of_pos hd le_rfl zero_le_one hs.1
  have ha : 0 ≤ A := by unfold A;positivity
  refine le_trans (b:=(1/order d)*∑ _i : Fin d, ∑ _j : Fin d, A) ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (j_pos hd).le
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    by_cases h : missing k i j = 0
    · rw [h,zero_mul]
      exact ha
    obtain ⟨hi,hj,_⟩ := indices h
    rw [missing_one h,one_mul,axis,ite_eq_right hj,mul_pow]
    have he := diff_sq hd hm hi hj hs.1.le
    refine (mul_le_mul_of_nonneg_left (info_upper hd hm hs.1 i) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sq_nonneg _))
        (by norm_num)) hp.le) (by positivity)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold A turns beta
  exact le_of_eq (by ring)

#print axioms scatter_le

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
