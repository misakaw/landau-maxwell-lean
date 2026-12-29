module
public import Sharp.SplitHeat29TangentData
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

theorem cold_offset (hd : 2 ≤ d) (hs : Standard μ) (hi : i ≠ k) (ht : 0 ≤ s) :
    0 ≤ beta d*thermalFactor d s*Velocity.diagonal μ i ∧
      beta d*thermalFactor d s*Velocity.diagonal μ i ≤ diffusivity μ k := by
  have hj := j_pos hd
  have hr := thermalFactor_pos d s
  have hz := hs.diag_nonneg i
  have hq := order_pos hd
  refine ⟨mul_nonneg (mul_nonneg hj.le hr.le) hz,?_⟩
  calc
    _ ≤ beta d*1*(order d*diffusivity μ k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (thermalFactor_le hd ht) hj.le)
        (Turn.cold_le hd hs hi) hz (by positivity)
    _ = _ := by unfold beta;field_simp

theorem cold_pos (hd : 2 ≤ d) (hs : Standard μ) (hi : i ≠ k) (ht : 0 ≤ s)
    (hδ : diffusivity μ k ≤ 1/2) : 1/2 ≤ prescribed μ s i := by
  have hh := (cold_offset hd hs hi ht).2.trans hδ
  have hm : 1 ≤ M d s := le_add_of_nonneg_right
    (div_nonneg (thermalFactor_pos d s).le (order_pos hd).le)
  rw [cold_M hd]
  linarith

theorem diff_sq (hd : 2 ≤ d) (hs : Standard μ) (hi : i ≠ k) (hj : j ≠ k)
    (ht : 0 ≤ s) :
    (prescribed μ s i-prescribed μ s j)^2 ≤ (diffusivity μ k)^2 := by
  obtain ⟨ha,hb⟩ := cold_offset hd hs hi ht
  obtain ⟨hc,he⟩ := cold_offset hd hs hj ht
  rw [cold_M hd μ i,cold_M hd μ j]
  apply sq_le_sq'
  · linarith only [hb,hc]
  linarith only [he,ha]

#print axioms cold_pos
#print axioms diff_sq

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
