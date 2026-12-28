module
public import Sharp.ShiftObserve28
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


/-- Three functions under the common integral, indexed by their role. -/
inductive Signal (d : ℕ) where
  | density
  | speed (i : Fin d)
  | score (i : Fin d)

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {Y V : Ω → Space d} {q : ℝ}

def Signal.read (k : Signal d) (q : ℝ) (n v : Space d) : Jet :=
  match k with
  | .density => densityJet q n v
  | .speed i => speedJet q n v i
  | .score i => scoreJet q n v i

theorem weight_meas (q : ℝ) (hY : Measurable Y) :
    Measurable (fun w => weightK q (Y w)) :=
  (smooth_gauss (d := d) (q^2)).continuous.measurable.comp (show Measurable (fun w => q • Y w) by fun_prop)

theorem sixth_meas (q : ℝ) (hY : Measurable Y) (hV : Measurable V) :
    Measurable (fun w => sixthK q (Y w) (V w)) := by
  refine (weight_meas q hY).mul ?_
  simp only [size,r2]
  fun_prop

theorem density_meas (q : ℝ) (hY : Measurable Y) (hV : Measurable V) :
    Jet.Meas (fun w => densityJet q (Y w) (V w)) := by
  have h₁ : Measurable (fun w => vdot (V w) (Y w)) := by unfold vdot; fun_prop
  have h₂ : Measurable (fun w => r2 (V w)) := by unfold r2; fun_prop
  have hg := weight_meas q hY
  exact ⟨hg,h₁.mul hg,((h₁.pow_const 2).sub h₂).mul hg⟩

theorem Signal.meas (k : Signal d) (q : ℝ) (hY : Measurable Y) (hV : Measurable V) :
    Jet.Meas (fun w => k.read q (Y w) (V w)) := by
  have h := density_meas q hY hV
  cases k with
  | density => exact h
  | speed i =>
    have hs : Jet.Meas (fun w => ⟨V w i,0,0⟩) :=
      ⟨(measurable_pi_apply i).comp hV,measurable_const,measurable_const⟩
    exact hs.product h
  | score i =>
    have hs : Jet.Meas (fun w => ⟨-(Y w i),V w i,0⟩) :=
      ⟨((measurable_pi_apply i).comp hY).neg,(measurable_pi_apply i).comp hV,measurable_const⟩
    exact hs.product h

theorem Signal.under (k : Signal d) (hq : 0 < q) (n v : Space d) :
    Jet.Under (k.read q n v) (4 * sixthK q n v) := by
  cases k with
  | density => exact density_under hq n v
  | speed i => exact (speed_minor n v hq i).under (weight_pos n hq).le (size_ge n v)
  | score i => exact (score_minor n v hq i).under (weight_pos n hq).le (size_ge n v)

theorem Signal.regular (k : Signal d) (hq : 0 < q) (n v : Space d) :
    Jet.Regular (fun t => k.read q (move n v t) v) := by
  cases k with
  | density => exact kernel_regular n v hq
  | speed i => exact speed_regular n v hq i
  | score i => exact score_regular n v hq i

def observe (ρ : Measure Ω) (q : ℝ) (Y V : Ω → Space d) (k : Signal d) :=
  Jet.mean ρ (fun w => k.read q (Y w) (V w))

def response (ρ : Measure Ω) (q : ℝ) (Y V : Ω → Space d) (i : Fin d) :=
  (observe ρ q Y V (.speed i)).pair (observe ρ q Y V (.score i))
    (observe ρ q Y V .density)

theorem observe_meas [SFinite ρ] {X : Type*} [MeasurableSpace X]
    {n : X → Ω → Space d} (hn : Measurable (fun a : X × Ω => n a.1 a.2))
    (hv : Measurable V) (k : Signal d) (q : ℝ) :
    Jet.Meas (fun x => observe ρ q (n x) V k) :=
  Jet.Meas.integral (F := fun x w => k.read q (n x w) (V w))
    (k.meas q hn (hv.comp measurable_snd))

theorem response_meas [SFinite ρ] {X : Type*} [MeasurableSpace X]
    {n : X → Ω → Space d} (hn : Measurable (fun a : X × Ω => n a.1 a.2))
    (hv : Measurable V) (i : Fin d) (q : ℝ) :
    Jet.Meas (fun x => response ρ q (n x) V i) :=
  (observe_meas hn hv (.speed i) q).pair (observe_meas hn hv (.score i) q)
    (observe_meas hn hv .density q)

#print axioms response_meas

end Shift

end
end Landau.Sharp
