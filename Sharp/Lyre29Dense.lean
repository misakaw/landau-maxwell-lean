module
public import Sharp.Lyre29Cancel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Lyre
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Velocity.Atom Landau.Angular
open Chime (Moments Converges)
open scoped RealInnerProductSpace
variable {μ ν : Measure (Space d)} {f g p q w : Space d → ℝ} {n : ℕ} {a s : ℝ}

def polys (μ : Measure (Space d)) : Submodule ℝ (Lp ℝ 2 μ) where
  carrier := {U | ∃ (n : ℕ) (f : Space d → ℝ), Poly n f ∧ ⇑U =ᵐ[μ] f}
  zero_mem' := ⟨0,fun _ => 0,.const _ _,Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro v w ⟨n,f,hf,hv⟩ ⟨m,g,hg,hw⟩
    refine ⟨max n m,_,(hf.mono (le_max_left _ _)).add (hg.mono (le_max_right _ _)),?_⟩
    filter_upwards [Lp.coeFn_add v w,hv,hw] with x ha hb hc
    rw [ha,Pi.add_apply,hb,hc]
  smul_mem' := by
    rintro a v ⟨n,f,hf,hv⟩
    refine ⟨n,_,hf.smul a,?_⟩
    filter_upwards [Lp.coeFn_smul a v,hv] with x ha hb
    rw [ha,Pi.smul_apply,hb]
    rfl

variable [IsProbabilityMeasure μ]

theorem dense (hc : Determinate d) (hm : Moments μ) (ht : Light μ)
    (hf : MemLp f 2 μ) : hf.toLp f ∈ (polys μ).topologicalClosure := by
  rw [← (polys μ).orthogonal_orthogonal_eq_closure]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro U hu
  have hh {g : Space d → ℝ} (hg : MemLp g 2 μ) :
      ⟪hg.toLp g,U⟫ = ∫ x, U x*g x ∂μ := by
    refine (lp_mean _ _).value.symm.trans (integral_congr_ae ?_)
    filter_upwards [hg.coeFn_toLp] with x hx
    rw [hx,mul_comm]
  rw [hh]
  refine annihilate hc hm ht ?_ hf
  intro n g hg
  rw [← hh (poly_lp hm hg)]
  exact ((polys μ).mem_orthogonal U).mp hu _ ⟨n,g,hg,(poly_lp hm hg).coeFn_toLp⟩

theorem approximate (hc : Determinate d) (hm : Moments μ) (ht : Light μ)
    (hf : MemLp f 2 μ) (E : Lp ℝ 2 μ →L[ℝ] ℝ) (hs : 0 < s) :
    ∃ n g, Poly n g ∧ ∃ hg : MemLp g 2 μ, ‖hf.toLp f-hg.toLp g‖^2 ≤ s ∧
      |E (hg.toLp g)-E (hf.toLp f)| ≤ s := by
  obtain ⟨G,hG,h⟩ := mem_closure_iff_seq_limit.mp (dense hc hm ht hf)
  let P := hf.toLp f
  have h₁ : Tendsto (fun n => ‖P-G n‖^2) atTop (𝓝 0) := by
    simpa [P] using ((tendsto_const_nhds (x:=P)).sub h).norm.pow 2
  have h₂ : Tendsto (fun n => |E (G n)-E P|) atTop (𝓝 0) := by
    simpa [Function.comp_def,P] using
      (((E.continuous.tendsto _).comp h).sub_const (E P)).abs
  obtain ⟨m,hl,hr⟩ := ((h₁.eventually (gt_mem_nhds hs)).and
    (h₂.eventually (gt_mem_nhds hs))).exists
  obtain ⟨n,g,hg,he⟩ := (show ∃ n g, Poly n g ∧ ⇑(G m) =ᵐ[μ] g from hG m)
  have hp := poly_lp hm hg
  have eq : G m = hp.toLp g := Lp.ext (he.trans hp.coeFn_toLp.symm)
  rw [eq] at hl hr
  exact ⟨n,g,hg,hp,hl.le,hr.le⟩

#print axioms dense
#print axioms approximate

end Lyre
end
end Landau.Sharp
