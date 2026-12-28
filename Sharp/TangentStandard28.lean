module
public import Sharp.TangentGaussian28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Tangent

open ProbabilityTheory Landau.Velocity.Atom
open scoped NNReal

variable {q : ℕ} {j : Fin (q+1)} {v x : Space (q+1)} {c θ : ℝ}


variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

def unitInc (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (k : Fin (n+1)) (w : Ω) :=
  (B (tick n (k.val+1)).toNNReal w - B (tick n k.val).toNNReal w) / Real.sqrt (delta n)

theorem unitInc_law (h : IsBrownianReal B P) (n : ℕ) (k : Fin (n+1)) :
    HasLaw (unitInc B n k) (gaussianReal 0 1) P := by
  have hd := delta_pos n
  have hh := gaussianReal_div_const (tick_inc_law h n k.val) (Real.sqrt (delta n))
  have he : NNReal.mk (Real.sqrt (delta n)^2) (sq_nonneg _) = (delta n).toNNReal :=
    NNReal.eq ((Real.sq_sqrt hd.le).trans (Real.coe_toNNReal _ hd.le).symm)
  rw [zero_div,he,div_self (Real.toNNReal_pos.mpr hd).ne'] at hh
  exact hh

def fluct (x : ℝ) := x^2-1

theorem fluct_meas : Measurable fluct := by unfold fluct; fun_prop

theorem fluct_mean : (∫ x, fluct x ∂gaussianReal 0 1) = 0 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral aemeasurable_id] at hv
  have hs : Integrable (fun x : ℝ => x^2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
  rw [show fluct = (fun x => x^2-1) from rfl, integral_sub hs (integrable_const _)]
  simp only [id_eq,integral_id_gaussianReal,sub_zero,NNReal.coe_one] at hv
  simp [hv]

theorem fluct_L2 : MemLp fluct 2 (gaussianReal 0 1) := by
  have h4 : MemLp (fun x : ℝ => x) (↑(4:ℕ) : ℝ≥0∞) (gaussianReal 0 1) :=
    memLp_id_gaussianReal' _ (by norm_num)
  have hs : MemLp (fun x : ℝ => x^2) 2 (gaussianReal 0 1) := by
    refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
    have hh := h4.integrable_norm_pow (by decide)
    simpa only [Real.norm_eq_abs,← pow_mul,show 2*2=4 by norm_num,
      (show Even (4:ℕ) from ⟨2,rfl⟩).pow_abs] using hh
  exact hs.sub (memLp_const 1)

def centeredInc (B : ℝ≥0 → Ω → ℝ) (n : ℕ) (k : Fin (n+1)) := fluct ∘ unitInc B n k

theorem centered_indep (h : IsBrownianReal B P) (n : ℕ) :
    iIndepFun (centeredInc B n) P :=
  (tick_indep h n).comp (fun _ x => fluct (x/Real.sqrt (delta n)))
    (fun _ => fluct_meas.comp (measurable_id.div_const _))

theorem centered_L2 (h : IsBrownianReal B P) (n : ℕ) (k : Fin (n+1)) :
    MemLp (centeredInc B n k) 2 P := (unitInc_law h n k).memLp_comp fluct_L2

theorem centered_mean (h : IsBrownianReal B P) (n : ℕ) (k : Fin (n+1)) :
    (∫ w, centeredInc B n k w ∂P) = 0 :=
  ((unitInc_law h n k).integral_comp fluct_meas.aestronglyMeasurable).trans fluct_mean

end Tangent

end
end Landau.Sharp
