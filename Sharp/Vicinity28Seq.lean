module
public import Sharp.Vicinity28Strict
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

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

namespace Vicinity

variable {ρ : ℕ → Measure (Space d)} {T : ℕ → ℝ} {k : Fin d}
    {p : Space d} {P : ℝ → Space d}

theorem eventually_success (hd : 2 ≤ d) (h : Along ρ atTop μ) (hk : AxialData μ k)
    (hT : Tendsto T atTop (𝓝 t)) (ht : 0 < t) (hb : ∀ n, T n ≤ b)
    (hp : ∀ i, 0 < p i) (hl : Turn.Level k p)
    (hP : ∀ i, ContinuousAt (fun t => P t i) t)
    (hc : ∀ n, Charges μ (star k) (T n) (P (T n)))
    (hI : invoice μ t p (P t) < ceiling d t) :
    ∀ᶠ n in atTop, Success (ρ n) k (T n) := by
  let ε := (ceiling d t - invoice μ t p (P t))/(2*t)
  have hε : 0 < ε := div_pos (sub_pos.mpr hI) (by positivity)
  have he : invoice μ t p (P t) + ε*t < ceiling d t := by
    have ha : ε*t = (ceiling d t - invoice μ t p (P t))/2 := by unfold ε; field_simp
    linarith only [hI,ha]
  have hh := h.cover_limit hd hT ht ε hp (P:=P ∘ T)
    (v:=P t) (fun i => (hP i).tendsto.comp hT)
  filter_upwards [uniform hd h hk p hT hb hε,
    hh.eventually_lt (ceiling_limit d hT ht) he] with n hD hg
  exact success_of_gap hd hp hl (hc n) hD hg

open Axial

def envelope3 (k : Fin 3) (t : ℝ) : Space 3 :=
  axis k (P3 (timeX t)) (Q3 (timeX t))

theorem seq3 {ρ : ℕ → Measure (Space 3)} {μ : Measure (Space 3)} {k : Fin 3}
    (hs : ∀ n, Standard (ρ n)) (h : Standard μ) (hk : AxialData μ k)
    (hδ : Tendsto (fun n => diffusivity (ρ n) k) atTop (𝓝 0))
    (hT : Tendsto T atTop (𝓝 t)) (ht : 0 < t) (hb : ∀ n, T n ∈ Ioc 0 Three.gate) :
    ∀ᶠ n in atTop, Success (ρ n) k (T n) := by
  have hu : t ≤ Three.gate := le_of_tendsto hT (Eventually.of_forall fun n => (hb n).2)
  have hc := (timeX_mono hu).trans Three.gate_time.le
  have hx := timeX_pos ht
  have hp : 0 < P3 (timeX t) := mul_pos (pow_pos hx 4) (envelopeP3_pos hx.le hc)
  have hq : 0 < Q3 (timeX t) := mul_pos (pow_pos hx 3) (envelopeW3_pos hx.le hc)
  obtain ⟨v,hv,hl,he⟩ := strict_row (by decide) h hk hp hq (by norm_num : (0:ℝ) < 1/6)
    (by norm_num) (Three.row ht hc)
  apply eventually_success (by decide) (approach (by decide) hs h hk hδ) hk
    hT ht (fun n => (hb n).2) hv hl (P:=envelope3 k) _ _ he
  · intro i
    by_cases hi : i=k
    · simp only [envelope3,axis,ite_eq_left hi]
      exact (derivativeP3 t).continuousAt
    simp only [envelope3,axis,ite_eq_right hi]
    exact (derivativeQ3 t).continuousAt
  intro n
  exact Three.charges hk h (hb n).1 ((timeX_mono (hb n).2).trans Three.gate_time.le)

#print axioms seq3

end Vicinity

end Dual

end
end Landau.Sharp
