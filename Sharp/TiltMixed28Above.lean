module
public import Sharp.TiltMixed28Compact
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


variable {f g : ℕ → ℝ} {L L' x y : ℝ}

theorem above_of_tendsto (h : Tendsto f atTop (𝓝 L)) : Above f L :=
  fun _ hε => (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).mono (fun _ hh =>
    (show _ < _ from hh).le)

theorem Above.mono (hh : Above f L) (hf : ∀ᶠ n in atTop, g n ≤ f n) (hl : L ≤ L') :
    Above g L' := by
  intro ε hε
  filter_upwards [hh _ hε,hf] with n hn hm
  exact hm.trans (hn.trans (add_le_add_left hl _))

theorem Above.majorant (hh : Above f L) :
    ∃ g : ℕ → ℝ, (∀ n, f n ≤ g n) ∧ Tendsto g atTop (𝓝 L) := by
  refine ⟨fun n => max (f n) L,fun n => le_max_left _ _,tendsto_order.mpr ⟨?_,?_⟩⟩
  · exact fun _ hu => Eventually.of_forall fun n => hu.trans_le (le_max_right _ _)
  intro v hv
  filter_upwards [hh _ (half_pos (sub_pos.mpr hv))] with n hn
  exact max_lt (by linarith) hv

theorem Above.add (hf : Above f L) (hg : Above g L') :
    Above (fun n => f n+g n) (L+L') := by
  obtain ⟨u,hu,hu'⟩ := hf.majorant
  obtain ⟨v,hv,hv'⟩ := hg.majorant
  exact (above_of_tendsto (hu'.add hv')).mono
    (Eventually.of_forall (fun n => add_le_add (hu n) (hv n))) le_rfl

theorem Above.mul (hf : Above f L) (hg : Above g L')
    (hp : ∀ᶠ n in atTop, 0 ≤ f n) (hq : ∀ᶠ n in atTop, 0 ≤ g n) :
    Above (fun n => f n*g n) (L*L') := by
  obtain ⟨u,hu,hu'⟩ := hf.majorant
  obtain ⟨v,hv,hv'⟩ := hg.majorant
  apply (above_of_tendsto (hu'.mul hv')).mono _ le_rfl
  filter_upwards [hp,hq] with n hn hm
  exact mul_le_mul (hu n) (hv n) hm (hn.trans (hu n))

theorem Above.root (hf : Above (fun n => (f n)^2) L) : Above f (Real.sqrt L) := by
  obtain ⟨u,hu,hu'⟩ := hf.majorant
  apply (above_of_tendsto hu'.sqrt).mono _ le_rfl
  filter_upwards with n
  exact (le_abs_self _).trans (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hu n))

theorem above_budget {A B C D : ℕ → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : ∀ᶠ n in atTop, f n ≤ A n+B n+C n+D n)
    (ha : Above (fun n => (A n)^2) (28/100*y*(52/100)))
    (hb : Above (fun n => (B n)^2) (501/1000*y*(51/100)))
    (hc : Above (fun n => (C n)^2) (152/100*y))
    (hd : Above (fun n => (D n)^2) (152/100*((5/3*x)^2*y))) :
    Above f (rate x*Real.sqrt y) := by
  apply (((ha.root.add hb.root).add hc.root).add hd.root).mono he
  apply budget hx hy <;> rw [Real.sq_sqrt (by positivity)]

#print axioms above_budget

end TiltMixed

end
end Landau.Sharp
