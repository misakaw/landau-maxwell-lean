module
public import Sharp.March29Volterra
@[expose] public section
namespace Landau.Sharp
open Set Filter Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace March

open MeasureTheory
open scoped NNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k D t : ℝ} {A : ℝ → E →L[ℝ] E} {x : E}

variable [CompleteSpace E]

theorem volterra_contract (ha : ContinuousOn A (Icc 0 1)) (x : E)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ‖A t‖ ≤ k/2) :
    ContractingWith (1/2 : ℝ≥0) (volterra ha x k) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  refine (volterra_distance ha x hb f g).trans_eq ?_
  norm_num
  ring

theorem solve_linear (ha : ContinuousOn A (Icc 0 1)) (x : E) :
    ∃ f : ℝ → E, Continuous f ∧ f 0 = x ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (A t (f t)) t := by
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image ha.norm
  let k := 2*B
  have hb : ∀ t ∈ Icc (0:ℝ) 1, ‖A t‖ ≤ k/2 := by
    intro t ht
    exact le_trans (hB (mem_image_of_mem _ ht)) (le_of_eq (by dsimp [k]; ring))
  have hc := volterra_contract ha x hb
  let f := ContractingWith.fixedPoint _ hc
  have hf : volterra ha x k f = f := hc.fixedPoint_isFixedPt
  refine ⟨liftIntegral A x k f,lift_cont ha x k f,by simp [liftIntegral],?_⟩
  intro t ht
  have he : Real.exp (-(k*t)) • liftIntegral A x k f t = f ⟨t,ht⟩ :=
    congrArg (fun z : Trace E => z ⟨t,ht⟩) hf
  have hd := lift_deriv ha x k f t
  rw [driving,clamp_at ht,← he,smul_smul,← Real.exp_add,add_neg_cancel,
    Real.exp_zero,one_smul] at hd
  exact hd

#print axioms solve_linear

end March
end
end Landau.Sharp
