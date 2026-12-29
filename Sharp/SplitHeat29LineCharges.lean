module
public import Sharp.SplitHeat29LineAxes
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

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

def infoCold (d : ℕ) (t : ℝ) := Line.V d t + 1/(1-thermalFactor d t)

theorem axis_info (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k)
    (hi : i ≠ k) (t : ℝ) :
    chordInfo μ 0 ((d:ℝ)/order d) t i = infoCold d t := by
  have he := congrFun (hk.excess hd hs t) i
  simp only [hk.var hs,axis,ite_eq_right hi] at he
  exact sub_eq_iff_eq_add.mp he

theorem fee_pair (hd : 2 ≤ d) (hs : Standard μ) (hk : AxialData μ k)
    (t r l c v : ℝ) :
    fee k (axis k r l) c v (chordInfo μ 0 ((d:ℝ)/order d) t) =
      2*r*(2*v*c+4*v^2*infoCold d t) := by
  have hq := order_pos hd
  let I := chordInfo μ 0 ((d:ℝ)/order d) t
  let f := fun i => r*(2*v*c+4*v^2*I i)
  have he : ∑ i, f i = f k + order d*(r*(2*v*c+4*v^2*infoCold d t)) := by
    refine combine k rfl fun i hi => ?_
    simp only [f,I,axis_info hd hs hk hi]
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ k)] at he
  unfold fee
  simp only [axis,ite_true]
  rw [add_left_cancel he]
  field_simp

theorem no_extra (hs : Standard μ) (hk : AxialData μ k) (p : Space d) (T t c : ℝ) :
    extra k (provision μ p T (Velocity.diagonal μ)) c t = 0 := by
  unfold extra
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hm : missing k i j = 0
  · rw [hm,zero_mul]
  obtain ⟨hi,hj,_⟩ := indices hm
  simp [provision,supplement,diffusivity,hk.cold hs hi,hk.cold hs hj]

theorem charge_pair {A : Scheme d} {Y Z : ℝ} (h : A.q t = axis k Y Z)
    (G : Profile) :
    G.charge A k t = 2*(G.axial t*Y+order d*G.H t*Z) := by
  rw [Profile.charge,h,axis_sum]
  simp only [Profile.diff,axis,ite_true]
  ring

#print axioms fee_pair
#print axioms no_extra

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
