module
public import Sharp.SplitHeat29WingHeat
public import Sharp.SplitHeat29WingCost
public import Sharp.Turn29CenterTransfer
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Wing
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreWing
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem multiplier : (order d-1)*(8/order d+4*δ/(d:ℝ)) =
    (1-p.j)*(8+4*p.y*p.w) := by
  have := v.good.hj.1
  have hn : 0 < p.j+1 := by positivity
  rw [v.q,v.width,v.d_eq]
  unfold Tray.D Tray.A Tray.n
  field_simp
  ring

theorem rent (hk : diffusivity μ k = δ) :
    Turn.Center.rent d (diffusivity μ k) (L d (high d T δ) (wc T) T t)
      (major d T δ t) (Orbit.clock.c t) t = p.rotateFee a t := by
  rw [Turn.Center.rent,hk, v.common, v.prices.2,v.clock_C,v.unit]
  change p.c^2/2*(order d-1)*δ*(p.u^2*p.ll a+p.sup a*t*(8/order d+4*δ/(d:ℝ)))=_
  have hv : p.c^2*p.u^2 = 1 := by
    have := v.good.u0
    unfold Tray.c
    field_simp
  have h : (order d-1)*(8/order d+4*δ/(d:ℝ)) = (1-p.j)*(8+4*p.y*p.w) :=
    v.multiplier
  rw [v.order_eq,v.width] at h ⊢
  unfold Tray.rotateFee Tray.surcharge
  linear_combination (p.q-1)*p.D*p.ll a/2 * hv + p.c^2/2*p.D*p.sup a*t*h


theorem expense (hm : Standard μ) (hk : diffusivity μ k = δ) (hδ : MinDiffusion μ δ) :
    Turn.Center.cost (profile d T δ) (scheme μ k T δ) μ k
      (L d (high d T δ) (wc T) T t) (major d T δ t) t
      (chordInfo μ δ ((d:ℝ)/order d) t) ≤ p.expense g a t := by
  have hc : (scheme μ k T δ).c t = Orbit.clock.c t := rfl
  have he : (profile d T δ).κ = 0 := rfl
  rw [Turn.Center.cost,he,mul_zero,zero_mul,add_zero,hc,v.fixed,v.rent hk]
  exact add_le_add (v.bill_le hm hk)
    (add_le_add (add_le_add (v.fee_le hm hk hδ) le_rfl) le_rfl)

end Feed

theorem running (hd : 4 ≤ d) (hm : Standard μ) (hk : diffusivity μ k = δ)
    (hδ : MinDiffusion μ δ) (hy : scale T ≤ 1/10)
    (hw : δ ∈ Icc 0 ((1+beta d)*scale T))
    (hbnd : 1 ≤ 8*(δ/((1+beta d)*scale T))+10*scale T) (t : ℝ) (ht : t ∈ Ioc 0 T) :
    ∃ r, HasDerivAt (account d T δ) r t ∧
      Turn.Center.cost (profile d T δ) (scheme μ k T δ) μ k
        (L d (high d T δ) (wc T) T t) (major d T δ t) t
        (chordInfo μ δ ((d:ℝ)/order d) t) ≤ r := by
  obtain ⟨p,g,a,v⟩ := feed hd ht hy hw hbnd
  exact ⟨p.price a,v.derivative,(v.expense hm hk hδ).trans v.comparison⟩

#print axioms running

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
