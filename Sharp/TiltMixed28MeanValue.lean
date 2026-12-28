module
public import Sharp.TiltMixed28Budget
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace TiltMixed

open Landau.Dynamics Landau.Velocity.Atom

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}


variable {x y : ℝ} {F G K : ℝ → ℝ → ℝ}

def increment (F : ℝ → ℝ → ℝ) (a x b : ℝ) : ℝ :=
  (F x 1 - F x b) - (F a 1 - F a b)

def charge (a x y b : ℝ) : ℝ :=
  (primitive x-primitive a)*Real.sqrt y*(1-b)

structure Derivatives (F G K : ℝ → ℝ → ℝ) (a x b : ℝ) : Prop where
  first : ∀ u ∈ Icc a x, ∀ v ∈ Icc b 1, HasDerivAt (F u) (G u v) v
  second : ∀ u ∈ Icc a x, ∀ v ∈ Icc b 1, HasDerivAt (fun r => G r v) (K u v) u

theorem segment {f g : ℝ → ℝ} (h : a < b)
    (hd : ∀ r ∈ Icc a b, HasDerivAt f (g r) r) :
    ∃ r ∈ Ioo a b, f b-f a = g r*(b-a) := by
  obtain ⟨r,hr,he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt) (fun z hz => hd z (Ioo_subset_Icc_self hz))
  exact ⟨r,hr,((eq_div_iff (sub_pos.mpr h).ne').mp he).symm⟩

/-- First take the transverse secant. The second mean-value point is
chosen after subtracting the primitive of the affine allowance. -/
theorem witness (hx : a < x) (hb : b < 1) (hd : Derivatives F G K a x b) (y : ℝ) :
    ∃ u ∈ Ioo a x, ∃ v ∈ Ioo b 1,
      increment F a x b - charge a x y b =
        (K u v-rate u*Real.sqrt y)*((x-a)*(1-b)) := by
  obtain ⟨v,hv,he⟩ := segment (f:=fun v => F x v - F a v)
    (g:=fun v => G x v - G a v) hb fun v hv =>
      (hd.first x (right_mem_Icc.mpr hx.le) v hv).sub
        (hd.first a (left_mem_Icc.mpr hx.le) v hv)
  obtain ⟨u,hu,hf⟩ := segment (f:=fun u => G u v - primitive u*Real.sqrt y)
    (g:=fun u => K u v - rate u*Real.sqrt y) hx fun u hu =>
      (hd.second u hu v (Ioo_subset_Icc_self hv)).sub ((primitive_diff u).mul_const _)
  refine ⟨u,hu,v,hv,?_⟩
  unfold increment charge
  rw [← mul_assoc,← hf]
  linarith only [he]

#print axioms witness

end TiltMixed

end
end Landau.Sharp
