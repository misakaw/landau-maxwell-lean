module
public import Sharp.TriEntropy28Combine
public import Sharp.TriEntropy28ApplyTaylor
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

open Landau.Dynamics Landau.Velocity.Atom Landau.Velocity.Walk
open Landau.Angular Landau.Sharp.Dual Landau.Sharp.Dual.Prompt
open TriMoment TriMoment.Rotation
variable {ι : Type} [Fintype ι] {A : Cloud ι 3} {μ : Measure (Space 3)}
variable {s t l δ η : ℝ}

variable {p : ι → ℝ} {v : ι → Tag} {u ε : ℝ}

open TriMoment.Angular (angle)
variable {N : ℕ} {z q Q : ℝ}

open scoped MatrixOrder
variable {a b c d : ℝ}

variable {K α β : ℝ}
open TriMoment.Angular (Remainder)

theorem compact_tests (ht : UniformTaylor) (hs : s ∈ Ioc (0:ℝ) (77/1521))
    (hl : l ∈ Icc (0:ℝ) (1/4)) (hd : s*l ≤ 1/200) (w : Tag) : Tests s l w := by
  constructor
  · intro a ha
    obtain ⟨K,hk,h⟩ := ht _ (ceiling_one a w)
    refine ⟨K,hk,fun N hn u hu => ?_⟩
    have hb : Band a u l := ⟨ha.1,hu.1,hu.2.trans hs.2,hl,
      (mul_le_mul_of_nonneg_right hu.2 hl.1).trans hd⟩
    exact hb.hot_test w hn hu.2 h
  · obtain ⟨K,hk,h⟩ := ht _ (ceiling_one s w)
    have hb : Band s s l := ⟨hs.1,le_rfl,hs.2,hl,hd⟩
    exact ⟨K,hk,fun _ hn _ hz => hb.cold_test w hn h hz⟩

theorem taylor_suffices (ht : UniformTaylor) : TaylorTest :=
  fun _ _ hs hl hd w => compact_tests ht hs hl hd w

theorem facing_of_gaussians (hc : TimeLaw) (hd : Differential) (hm : Moments)
    (ht : UniformTaylor) : FacingTest :=
  facing_of_calculus hc hd hm (taylor_suffices ht)

open Landau.Paper.TwoBeamAudit

theorem sharp_of_gaussians (hc : TimeLaw) (hd : Differential) (hm : Moments)
    (ht : UniformTaylor) : Twin.bestConstant 3 = 4 :=
  sharp_of_facing (facing_of_gaussians hc hd hm ht)

#print axioms taylor_suffices
#print axioms sharp_of_gaussians

end TriEntropy
end
end Landau.Sharp
