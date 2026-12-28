module
public import Sharp.PlaneTilt28Law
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

def bandOK (t δ : ℝ) : Prop :=
  0 < t ∧ scale t ≤ 3/25 ∧ δ ∈ Ioo 0 1

theorem thermal (ha : bandOK t δ) : 1/2 ≤ thermalFactor 2 t := by
  rw [thermal_two,PlaneBox.power]
  have hu : 22/25 ≤ u t := by
    have he : scale t = 1-u t := rfl
    linarith only [he,ha.2.1]
  exact (by norm_num : (1:ℝ)/2 ≤ (22/25)^4).trans
    (pow_le_pow_left₀ (by norm_num) hu 4)

def scaledKernel (j : Fin 2) (δ t : ℝ) (v : Space 2) :=
  Moving.output j t (exampleLaw j δ) (Moving.label j t v)

theorem scaled_control (ha : bandOK t δ) (j : Fin 2) (v : Space 2) :
    Moving.Good (scaledKernel j δ t v) ∧
    Moving.H (scaledKernel j δ t v) = entropyAt (kernel j δ v) t + 3/2 * Real.log t := by
  obtain ⟨hs,hj,hm⟩ := example_correct j ha.2.2
  have he := CommonLinear.control le_rfl hs ha.1 (thermal ha) hm (Moving.label j t v)
  rw [Moving.start_label j ha.1,kernel_identity hs hj] at he
  norm_num at he
  exact he

variable {τ z : ℕ → ℝ} {V : ℕ → Space 2}

theorem data_tendsto (j : Fin 2) (ha : bandOK t δ) (h : ∀ n, bandOK (τ n) (z n))
    (ht : Tendsto τ atTop (𝓝 t)) (hz : Tendsto z atTop (𝓝 δ)) :
    Tendsto (fun n => Moving.data j (τ n) (exampleLaw j (z n))) atTop
      (𝓝 (Moving.data j t (exampleLaw j δ))) := by
  have he (r : ℝ) {a : ℝ} (hh : a ∈ Ioo (0:ℝ) 1) (i : Fin 2) :
      Moving.data j r (exampleLaw j a) i = if i=j then a/r else 2-a := by
    obtain ⟨hs,hj,_⟩ := example_correct j hh
    by_cases hi : i=j
    · simp [Moving.data,hi,← hj]
    rw [Moving.data,ite_eq_right hi,PlaneMix.other hs hi,← hj,ite_eq_right hi]
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [he t ha.2.2,fun n => he (τ n) (h n).2.2]
  by_cases hi : i=j
  · simp only [hi,ite_true]
    exact hz.div ht ha.1.ne'
  simp only [ite_eq_right hi]
  exact hz.const_sub _

theorem label_tendsto (j : Fin 2) (hp : 0 < t)
    (ht : Tendsto τ atTop (𝓝 t)) (hv : Tendsto V atTop (𝓝 v)) :
    Tendsto (fun n => Moving.label j (τ n) (V n)) atTop (𝓝 (Moving.label j t v)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := tendsto_pi_nhds.mp hv i
  by_cases hi : i=j
  · simp only [Moving.label,ite_eq_left hi];exact h
  simp only [Moving.label,ite_eq_right hi]
  exact h.div ht.sqrt (Real.sqrt_pos.mpr hp).ne'

#print axioms scaled_control
#print axioms data_tendsto

end PlaneTilt

end
end Landau.Sharp
