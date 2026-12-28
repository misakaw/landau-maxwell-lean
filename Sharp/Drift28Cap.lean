module
public import Sharp.Drift28End
public import Sharp.Beam28Weak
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

open Landau.Velocity.Walk

namespace Delta

variable [NeZero d] {G : Gauge} {R : Clock} {k : Fin d} {δ : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d}
    {C : ℝ → ℝ} {p P U : Space d}

theorem estimate (hR : R.Valid t) (hv : MomentFlow ν) (he : ν 0 = B.start) (ht : 0 < t)
    (hk : ∀ i, Velocity.diagonal B.start i ≤ Velocity.diagonal B.start k)
    (hm : MinDiffusion B.start δ)
    (hp : ∀ i, 0 < p i) (hl : Turn.Level k p) (h : G.Valid (R.scheme B.start k p t) t)
    (h₀ : G.start (evolve p t 0) B.start k ≤ C 0)
    (hC : ContinuousOn C (Icc 0 t))
    (hD : ∀ s ∈ Ioc 0 t, ∃ r, HasDerivAt C r s ∧
      G.due (R.scheme B.start k p t) B.start k p t s ≤ r)
    (hc : C t ≤ allowance B.start k t (R.u t) (G.H t) G.κ p P)
    (hb : t ≤ 1/2 ∨ G.κ = 0)
    (hs : 2*G.κ * deriv (Shift.cloudEnergy B k t) 1 ≤
      ∑ i, U i * tagInfo B (tagLogKernel B 0 t) i)
    (hw : ∀ i, 0 ≤ 1/p i - 2*G.H t + U i) :
    2*R.u t * dissipationAt ν t ≤ price B.start k t (R.u t) (G.H t) G.κ p P U
      (chordInfo B.start δ ((d:ℝ)/order d) t) := by
  have hn : Standard B.start := he ▸ hv.normal 0 le_rfl
  have ha := Gauge.physical hR hv.dim (rich hv.dim hn) hv he ht hk hp hl h h₀ hC hD
  have htop : (R.scheme B.start k p t).p t = p := evolve_top p t
  have hh := ha.upper (P:=P) hv he hb (by rw [htop];exact hc) hs
    (by rw [htop];exact hw) (chord_bound hv.dim hn hm ht)
  rw [htop] at hh
  exact hh

omit [NeZero d] in
theorem scale_bound (ht : 0 < t) (hr : 0 < r)
    (h : 2*r*dissipationAt ν t ≤
      2*((order d + 2)*r*Axial.u (Axial.timeX t)/Axial.s (Axial.timeX t))) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  have hu := show 0 < Axial.u (Axial.timeX t) by rw [unit_eq];exact Real.exp_pos _
  have hs : 0 < Axial.s (Axial.timeX t) := by
    rw [Axial.s,unit_eq]
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hh := (le_div_iff₀ hs).mp (show r*dissipationAt ν t ≤
    (order d+2)*r*Axial.u (Axial.timeX t)/Axial.s (Axial.timeX t) from by linarith only [h])
  unfold ScaledD
  rw [← Axial.time_scale,div_mul_eq_mul_div,div_le_iff₀ hu]
  apply le_of_mul_le_mul_left _ hr
  rw [order_eq d]
  linarith only [hh]

#print axioms estimate
#print axioms scale_bound

end Delta

end Dual

end
end Landau.Sharp
