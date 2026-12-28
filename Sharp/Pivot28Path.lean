module
public import Sharp.Pivot28Root
public import Sharp.Pivot28Curve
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

namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

variable {σ l u : ℝ} {f : ℝ → ℝ}

/-- The axial mean motion, the Gaussian angle identity, and the
mixed parameter-score term for a fixed final scale. -/
def HotStep (t σ l : ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ v w n, HasDerivAt f
      (v-f u/2 + (t*u/σ^2)*(w-f u) + n) u ∧
    (2*v)^2 ≤ 69/100*(11/125*l) ∧
    w^2 ≤ (3*69/100*l)*(17/10*l) ∧
    n^2 ≤ 69/50*l*(meanCost t σ l u + matrixCost l u)

theorem hot_step (h : Window t σ l) (hu : u ∈ Ioo 0 σ)
    (hd : HotStep t σ l f u) :
    ∃ D, HasDerivAt f D u ∧ (0 ≤ f u →
      D ≤ (Real.sqrt l/8+scoreRoot σ l)+2*(t*l/σ^2)*u) := by
  obtain ⟨v,w,n,hD,hv,hw,hn⟩ := hd
  have ht := h.time
  have hu' := hu.1
  have hp := h.pos
  refine ⟨_,hD,fun hf => ?_⟩
  have ha := hot_velocity h.low hv
  have hb := mul_le_mul_of_nonneg_left ((sub_le_self w hf).trans (hot_angle h.low hw))
    (show 0 ≤ t*u/σ^2 by positivity)
  have hc := hot_score h ⟨hu.1.le,hu.2.le⟩ hn
  rw [show t*u/σ^2*(2*l) = 2*(t*l/σ^2)*u by ring] at hb
  linarith only [ha,hb,hc,hf]

theorem hot_path (h : Window t σ l)
    (h₀ : ∀ e : ℝ, 0 < e → ∀ᶠ u in 𝓝[>] (0 : ℝ), f u ≤ e)
    (hc : ContinuousOn f (Ioc 0 σ)) (hd : ∀ u ∈ Ioo 0 σ, HotStep t σ l f u) :
    f σ ≤ hotBudget t σ l := by
  have ht := h.time
  have hl := h.low
  have hp := h.pos
  have ha := from_zero hp (show 0 ≤ Real.sqrt l/8+scoreRoot σ l by
    exact add_nonneg (by positivity) (Real.sqrt_nonneg _))
    (show 0 ≤ t*l/σ^2 by positivity) h₀ hc (fun u hu => hot_step h hu (hd u hu))
  rw [div_mul_cancel₀ _ (by positivity : σ^2 ≠ 0)] at ha
  exact ha

/-- The rotation can be varied at fixed transverse score. The term
proportional to the current value comes from Gaussian integration by parts. -/
def AngleStep (t l : ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ v, HasDerivAt f (t*(v-u*f u)) u ∧ v^2 ≤ (2*l*(44/25))*(17/10*l)

theorem angle_path (ht : 0 < t) (hl : 0 ≤ l) (hf : f 0 = 0)
    (hc : ContinuousOn f (Icc 0 1)) (hd : ∀ u ∈ Ico 0 1, AngleStep t l f u) :
    f 1 ≤ 5/2*t*l := by
  apply on_unit (by positivity) hf.le hc
  intro u hu
  obtain ⟨v,hD,hv⟩ := hd u hu
  refine ⟨_,hD,fun h₁ => ?_⟩
  have hh := mul_le_mul_of_nonneg_left
    ((sub_le_self v (mul_nonneg hu.1 h₁)).trans (cold_angle hl hv)) ht.le
  exact hh.trans_eq (by ring)

/-- Restore the two transverse eigenvalues from their average. -/
def RestoreStep (σ l : ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ v w, HasDerivAt f (v+w) u ∧
    v^2 ≤ 7/40*(σ*l)^2*(69/50*l) ∧ w^2 ≤ 7/40*(σ*l)^2*(9*σ*l)

theorem restore_path (h : Window t σ l)
    (hc : ContinuousOn f (Icc 0 1)) (hd : ∀ u ∈ Ico 0 1, RestoreStep σ l f u) :
    f 1 ≤ f 0+σ*l*Real.sqrt l := by
  have hl := h.low
  have hp := h.pos
  rw [add_comm,← sub_le_iff_le_add]
  refine on_unit (f:=fun u => f u-f 0) (by positivity) (by simp)
    (hc.sub continuousOn_const) ?_
  intro u hu
  obtain ⟨v,w,hD,hv,hw⟩ := hd u hu
  exact ⟨_,hD.sub_const _,fun _ => restoring_pair h hv hw⟩

#print axioms hot_path
#print axioms angle_path
#print axioms restore_path

end Prompt.Pivot

end Dual

end
end Landau.Sharp
