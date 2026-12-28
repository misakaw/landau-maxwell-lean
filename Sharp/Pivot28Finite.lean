module
public import Sharp.Pivot28Path
public import Sharp.Pivot28Half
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

variable {σ l u v w ε : ℝ} {f : ℝ → ℝ}

theorem restoring_28 (h : Window t σ l)
    (ha : v^2 ≤ 7/40*(σ*l)^2*(69/50*l))
    (hb : w^2 ≤ 7/40*(σ*l)^2*(28*σ*l)) :
    v+w ≤ σ*l*Real.sqrt l := by
  have hp := h.pos
  have hl := h.low
  have hh : 0 ≤ σ*l*Real.sqrt l := by positivity
  have he : (σ*l*Real.sqrt l)^2 = (σ*l)^2*l := by rw [mul_pow,Real.sq_sqrt hl]
  have hk := mul_le_mul_of_nonneg_right h.top (show 0 ≤ (σ*l)^2*l by positivity)
  have he' : (v+w)^2 ≤ (σ*l*Real.sqrt l)^2 := by
    rw [he]
    linarith only [ha,hb,hk,sq_nonneg (v-w),show 0 ≤ (σ*l)^2*l by positivity]
  exact le_of_sq_le_sq he' hh

/-- The angular generator uses a sum of independent finite increments.
The variance may be strictly less than the terminal time. -/
def AxialApprox (t σ l ε : ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ v w n m e, HasDerivAt f
      (v-f u/2 + (m*u/σ^2)*(w-f u) + n + e) u ∧
    m ∈ Icc 0 t ∧ e ≤ ε ∧
    (2*v)^2 ≤ 341/500*(89/1000*l) ∧
    w^2 ≤ (3*69/100*l)*(17/10*l) ∧
    n^2 ≤ 69/50*l*(halfMean t σ l u + halfMatrix l u)

def TurnApprox (t l ε : ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ v m e, HasDerivAt f (m*(v-u*f u)+e) u ∧
    m ∈ Icc 0 t ∧ e ≤ ε ∧ v^2 ≤ (2*l*(44/25))*(17/10*l)

def RestoreApprox (σ l : ℝ) (f : ℝ → ℝ) (u : ℝ) : Prop :=
  ∃ v w, HasDerivAt f (v+w) u ∧
    v^2 ≤ 7/40*(σ*l)^2*(69/50*l) ∧
    w^2 ≤ 7/40*(σ*l)^2*(28*σ*l)

theorem axial_short (h : Window t σ l) (hl : l ≤ 1/4)
    (hu : u ∈ Icc 0 σ) (hd : AxialApprox t σ l ε f u) :
    ∃ D, HasDerivAt f D u ∧ (0 ≤ f u →
      D ≤ (Real.sqrt l/8+scoreRoot σ l+ε)+2*(t*l/σ^2)*u) := by
  obtain ⟨v,w,n,m,e,hD,hm,he,hv,hw,hn⟩ := hd
  have hp := hu.1
  have hl₀ := h.low
  have hm₀ := hm.1
  refine ⟨_,hD,fun hf => ?_⟩
  have ha := hot_velocity hl₀ (half_velocity hl₀ hv)
  have hm' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm.2 hp) (sq_nonneg σ)
  have hb := mul_le_mul_of_nonneg_left ((sub_le_self w hf).trans (hot_angle hl₀ hw))
    (show 0 ≤ m*u/σ^2 by positivity)
  have hc := hot_score h hu (hn.trans
    (mul_le_mul_of_nonneg_left (h.half_cost hu hl) (by positivity)))
  have hk := mul_le_mul_of_nonneg_right hm' (show 0 ≤ 2*l by positivity)
  rw [show t*u/σ^2*(2*l) = 2*(t*l/σ^2)*u by ring] at hk
  linarith only [ha,hb,hc,hk,hf,he]

theorem approx_axial (h : Window t σ l) (hl : l ≤ 1/4) (he : 0 < ε)
    (ha : a ∈ Icc 0 σ) (h₀ : f a ≤ ε)
    (hc : ContinuousOn f (Icc a σ))
    (hd : ∀ u ∈ Ico a σ, AxialApprox t σ l ε f u) :
    f σ ≤ hotBudget t σ l + ε*(1+2*σ) := by
  have ht := h.time
  have hl₀ := h.low
  have hp := h.pos
  have hq := compare ha.1 ha.2
    (show 0 ≤ Real.sqrt l/8+scoreRoot σ l+ε by unfold scoreRoot; positivity)
    (show 0 ≤ t*l/σ^2 by positivity) he h₀ hc
    (fun u hu => axial_short h hl ⟨ha.1.trans hu.1,hu.2.le⟩ (hd u hu))
  rw [div_mul_cancel₀ _ (by positivity : σ^2 ≠ 0)] at hq
  unfold hotBudget
  linarith only [hq]

theorem approx_turn (h : Window t σ l) (he : 0 < ε)
    (h₀ : f 0 = 0) (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ u ∈ Ico 0 1, TurnApprox t l ε f u) :
    f 1 ≤ 5/2*t*l+ε := by
  have ht := h.time
  have hl := h.low
  apply on_unit (by positivity) h₀.le hc
  intro u hu
  obtain ⟨v,m,e,hD,hm,herr,hv⟩ := hd u hu
  refine ⟨_,hD,fun hf => ?_⟩
  have ha := mul_le_mul_of_nonneg_left
    ((sub_le_self v (mul_nonneg hu.1 hf)).trans (cold_angle hl hv)) hm.1
  have hb := mul_le_mul_of_nonneg_right hm.2 (show 0 ≤ 5/2*l by positivity)
  linarith only [ha,hb,herr]

theorem approx_restore (h : Window t σ l)
    (hc : ContinuousOn f (Icc 0 1))
    (hd : ∀ u ∈ Ico 0 1, RestoreApprox σ l f u) :
    f 1 ≤ f 0+σ*l*Real.sqrt l := by
  have hl := h.low
  have hp := h.pos
  rw [add_comm,← sub_le_iff_le_add]
  refine on_unit (f:=fun u => f u-f 0) (by positivity) (by simp)
    (hc.sub continuousOn_const) ?_
  intro u hu
  obtain ⟨v,w,hD,hv,hw⟩ := hd u hu
  exact ⟨_,hD.sub_const _,fun _ => restoring_28 h hv hw⟩

#print axioms restoring_28
#print axioms approx_axial
#print axioms approx_turn
#print axioms approx_restore

end Prompt.Pivot

end Dual

end
end Landau.Sharp
