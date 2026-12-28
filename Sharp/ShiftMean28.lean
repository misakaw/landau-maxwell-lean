module
public import Sharp.ShiftMinor28
public import Mathlib.Analysis.Calculus.ParametricIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Shift

open Landau.Dynamics Landau.Velocity.Atom


namespace Jet

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {f u v p : Ω → Jet} {D : Ω → ℝ} {M : ℝ}

def mean (ρ : Measure Ω) (f : Ω → Jet) : Jet where
  val := ∫ w, (f w).val ∂ρ
  first := ∫ w, (f w).first ∂ρ
  second := ∫ w, (f w).second ∂ρ

structure Meas (f : Ω → Jet) : Prop where
  val : Measurable (fun w => (f w).val)
  first : Measurable (fun w => (f w).first)
  second : Measurable (fun w => (f w).second)

structure Int (ρ : Measure Ω) (f : Ω → Jet) : Prop where
  val : Integrable (fun w => (f w).val) ρ
  first : Integrable (fun w => (f w).first) ρ
  second : Integrable (fun w => (f w).second) ρ

structure Under (j : Jet) (m : ℝ) : Prop where
  val : |j.val| ≤ m
  first : |j.first| ≤ m
  second : |j.second| ≤ m

theorem Under.mono {j : Jet} {m m' : ℝ} (h : Under j m) (hle : m ≤ m') :
    Under j m' := ⟨h.val.trans hle,h.first.trans hle,h.second.trans hle⟩

theorem Meas.int (hf : Meas f) (hD : Integrable D ρ)
    (h : ∀ᵐ w ∂ρ, Under (f w) (D w)) : Int ρ f := by
  refine ⟨hD.mono' hf.val.aestronglyMeasurable ?_,hD.mono' hf.first.aestronglyMeasurable ?_,
    hD.mono' hf.second.aestronglyMeasurable ?_⟩
  · filter_upwards [h] with w hw
    exact (Real.norm_eq_abs _).trans_le hw.val
  · filter_upwards [h] with w hw
    exact (Real.norm_eq_abs _).trans_le hw.first
  · filter_upwards [h] with w hw
    exact (Real.norm_eq_abs _).trans_le hw.second

theorem Under.mean (hD : Integrable D ρ) (h : ∀ᵐ w ∂ρ, Under (f w) (D w)) :
    Under (Jet.mean ρ f) (∫ w, D w ∂ρ) := by
  refine ⟨?_,?_,?_⟩ <;> rw [← Real.norm_eq_abs] <;>
    apply norm_integral_le_of_norm_le hD
  · filter_upwards [h] with w hw
    exact (Real.norm_eq_abs _).trans_le hw.val
  · filter_upwards [h] with w hw
    exact (Real.norm_eq_abs _).trans_le hw.first
  · filter_upwards [h] with w hw
    exact (Real.norm_eq_abs _).trans_le hw.second

theorem Meas.product (hu : Meas u) (hv : Meas v) :
    Meas (fun w => (u w).product (v w)) :=
  ⟨hu.val.mul hv.val,(hu.first.mul hv.val).add (hu.val.mul hv.first),
    ((hu.second.mul hv.val).add ((measurable_const.mul hu.first).mul hv.first)).add
      (hu.val.mul hv.second)⟩

theorem Meas.quotient (hu : Meas u) (hp : Meas p) :
    Meas (fun w => (u w).quotient (p w)) := by
  have hm := hu.val.div hp.val
  have hn := (hu.first.sub (hm.mul hp.first)).div hp.val
  exact ⟨hm,hn,((hu.second.sub ((measurable_const.mul hn).mul hp.first)).sub
    (hm.mul hp.second)).div hp.val⟩

theorem Meas.pair (hu : Meas u) (hv : Meas v) (hp : Meas p) :
    Meas (fun w => (u w).pair (v w) (p w)) := (hu.product hv).quotient hp

theorem Meas.integral [SFinite ρ] {X : Type*} [MeasurableSpace X] {F : X → Ω → Jet}
    (h : Meas (fun y : X × Ω => F y.1 y.2)) :
    Meas (fun x => mean ρ (F x)) :=
  ⟨h.val.stronglyMeasurable.integral_prod_right'.measurable,
    h.first.stronglyMeasurable.integral_prod_right'.measurable,
    h.second.stronglyMeasurable.integral_prod_right'.measurable⟩

def Local (ρ : Measure Ω) (F : ℝ → Ω → Jet) : Prop :=
  ∀ t : ℝ, ∃ D : Ω → ℝ, Integrable D ρ ∧
    ∀ᵐ w ∂ρ, ∀ z : ℝ, |z-t| ≤ 1 → Under (F z w) (D w)

variable {F : ℝ → Ω → Jet}

theorem Local.int (h : Local ρ F) (hm : ∀ t, Meas (F t)) (t : ℝ) : Int ρ (F t) := by
  obtain ⟨D,hD,hu⟩ := h t
  exact (hm t).int hD (hu.mono fun w hw => hw t (by simp))

theorem regular_mean (h : Local ρ F) (hm : ∀ t, Meas (F t))
    (hr : ∀ w, Regular (fun t => F t w)) :
    Regular (fun t => mean ρ (F t)) := by
  intro t
  obtain ⟨D,hD,hu⟩ := h t
  have hs := Metric.ball_mem_nhds t (show (0:ℝ) < 1 by norm_num)
  have ht := h.int hm t
  refine ⟨?_,?_⟩
  · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t w => (F t w).val) (F' := fun t w => (F t w).first) (bound := D) hs
      (Eventually.of_forall fun z => (hm z).val.aestronglyMeasurable)
      ht.val (hm t).first.aestronglyMeasurable
      (hu.mono fun w hw z hz => (Real.norm_eq_abs _).trans_le
        (hw z (by rw [Metric.mem_ball,Real.dist_eq] at hz; exact hz.le)).first)
      hD (ae_of_all _ fun w z _ => (hr w z).1)).2
  · exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun t w => (F t w).first) (F' := fun t w => (F t w).second) (bound := D) hs
      (Eventually.of_forall fun z => (hm z).first.aestronglyMeasurable)
      ht.first (hm t).second.aestronglyMeasurable
      (hu.mono fun w hw z hz => (Real.norm_eq_abs _).trans_le
        (hw z (by rw [Metric.mem_ball,Real.dist_eq] at hz; exact hz.le)).second)
      hD (ae_of_all _ fun w z _ => (hr w z).2)).2

#print axioms regular_mean

end Jet

end Shift

end
end Landau.Sharp
