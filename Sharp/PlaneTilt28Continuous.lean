module
public import Sharp.PlaneTilt28Regular
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


open Landau.Dynamics Landau.Velocity.Atom
variable {δ : ℝ} {j : Fin 2} {v : Space 2}
variable {τ z : ℕ → ℝ} {V : ℕ → Space 2}

theorem entropy_tendsto (j : Fin 2) (ha : bandOK t δ) (h : ∀ n, bandOK (τ n) (z n))
    (ht : Tendsto τ atTop (𝓝 t)) (hz : Tendsto z atTop (𝓝 δ)) (hv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n => entropyAt (kernel j (z n) (V n)) (τ n)) atTop
      (𝓝 (entropyAt (kernel j δ v) t)) := by
  have hh := data_tendsto j ha h ht hz
  have hl := label_tendsto j ha.1 ht hv
  have hb : ∀ᶠ n in atTop, Moving.Good (scaledKernel j (z n) (τ n) (V n)) :=
    Eventually.of_forall fun n => (scaled_control (h n) j (V n)).1
  obtain ⟨F,hF⟩ := Moving.good_along hb
  obtain ⟨M,hM⟩ := Moving.terminal_moments j ht hl hh
  have hm := Moving.strong_H (μ:=Moving.output j t (exampleLaw j δ) (Moving.label j t v))
    le_rfl (fun _ hφ hk => Moving.terminal_limit j ht hl hh hφ hk)
    hF (Eventually.of_forall hM)
  have hc : Tendsto (fun n => Moving.H (scaledKernel j (z n) (τ n) (V n)))
      atTop (𝓝 (Moving.H (scaledKernel j δ t v))) := hm.2.2.2
  simp only [(scaled_control ha j v).2,fun n => (scaled_control (h n) j (V n)).2] at hc
  simpa only [add_sub_cancel_right] using
    hc.sub ((ht.log ha.1.ne').const_mul (3/2:ℝ))

abbrev Parameters := ℝ × ℝ × Space 2

def strip : Set Parameters := {p | bandOK p.1 p.2.1}

theorem point_continuous (j : Fin 2) (a : ℝ) :
    ContinuousOn (fun p : Parameters => pointEntropy j p.2.1 p.1 p.2.2 a) strip := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  intro p
  apply tendsto_iff_seq_tendsto.2
  intro u hu
  have he := (continuous_subtypeVal.tendsto p).comp hu
  have hv : Continuous (fun q : Parameters => q.2.2 j • e j + a • Shift.off j q.2.2) := by
    unfold Shift.off
    fun_prop
  exact entropy_tendsto j (τ:=fun n => (u n).val.1) (z:=fun n => (u n).val.2.1)
    (V:=fun n => (u n).val.2.2 j • e j + a • Shift.off j (u n).val.2.2)
    p.property (fun n => (u n).property) ((continuous_fst.tendsto _).comp he)
    ((continuous_snd.fst.tendsto _).comp he) ((hv.tendsto _).comp he)

theorem gain_continuous (j : Fin 2) (h : ℝ) :
    ContinuousOn (fun p : Parameters => gain j p.1 p.2.1 h p.2.2) strip :=
  (point_continuous j (1+h)).sub (point_continuous j 1)

#print axioms entropy_tendsto
#print axioms gain_continuous

end PlaneTilt

end
end Landau.Sharp
