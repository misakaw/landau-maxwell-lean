module
public import Sharp.Slide28Window
public import Sharp.Slide28Direct
public import Sharp.Slide28Rate
public import Sharp.Slide28Bound
public import Sharp.Charge28Result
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

namespace Prompt.Slide
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T x δ κ : ℝ}

open Landau.Velocity.Walk
variable {ι : Type} [Fintype ι] {C : Cloud ι 3} {ξ : Curve 3}

theorem price_bound (hv : MomentFlow ξ) (he : ξ 0 = C.start) (ht : 0 < t)
    (hm : MinDiffusion C.start (diffusivity C.start k))
    (hz : Zone (Axial.timeX t) (diffusivity C.start k)) (hb : t ≤ 1/2)
    (κ W U : ℝ) (hw : 0 < W) (hu : 0 < U)
    (hp : ∀ i, 0 ≤ 1/weights k W U i-2*heat (Axial.timeX t) (diffusivity C.start k)+
      (0 : Space 3) i) :
    let x := Axial.timeX t
    let δ := diffusivity C.start k
    2*x*dissipationAt ξ t ≤
      amount x δ κ (topH x δ κ) (topC x δ κ) W U +
        2*κ*deriv (Shift.cloudEnergy C k t) 1 := by
  let x := Axial.timeX t
  let δ := diffusivity C.start k
  let A := 1/W
  let B := 1/U
  have ha : 0 < A := one_div_pos.mpr hw
  have hc : 0 < B := one_div_pos.mpr hu
  have hn : Standard C.start := he ▸ hv.normal 0 le_rfl
  have hk (i : Fin 3) : Velocity.diagonal C.start i ≤ Velocity.diagonal C.start k := by
    have hh := hm.2.2 i
    unfold diffusivity at hh
    have hh' := (div_le_div_iff_of_pos_right (order_pos Early.h3)).mp hh
    linarith only [hh']
  have hd (s : ℝ) (hs : s ∈ Ioc 0 t) := due (κ := κ) hn ha hc hk hz hs
    (charges _ hn k hz.top _ hs.1)
  have hq := estimate (P:=invoice C.start k t κ (topH x δ κ) (topC x δ κ))
    (Clock.valid_basic t) hv he ht hk hm (Early.axis_pos k ha hc) (Early.axis_level k A B)
    (valid δ κ t C.start k (axis k A B)) (start hn k κ A B t)
    (bill_cont k δ κ A B t).continuousOn hd (terminal C.start k κ A B t).le (Or.inl hb) hp
  exact hq.trans (add_le_add (amount_bound hn ht k κ (topH x δ κ) (topC x δ κ) hw hu)
    le_rfl)

theorem cloud (hv : MomentFlow ξ) (he : ξ 0 = C.start) (ht : 0 < t)
    (hm : MinDiffusion C.start (diffusivity C.start k)) (hs : inside t (diffusivity C.start k))
    (he' : deriv (Shift.cloudEnergy C k t) 1 ≤ threshold t (diffusivity C.start k)) :
    ScaledD ξ t ≤ 4 := by
  let x := Axial.timeX t
  let δ := diffusivity C.start k
  let r := δ / x
  have hr : Range x r := range_of_inside ht hs
  have hd : δ = x*r := (mul_div_cancel₀ δ hr.pos.ne').symm
  have hz : Zone x δ := hd.symm ▸ hr.zone
  obtain ⟨hw,_,hu⟩ := hr.positive
  have hq := price_bound hv he ht hm hz (small hs) (shift x r)
    (win x r) (cold x r) hw hu (hr.weights hd k)
  have hp := mul_le_mul_of_nonneg_left he' (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hr.shifted.le)
  have hm' := hq.trans ((add_le_add le_rfl hp).trans (hr.result hd))
  have hh := Delta.scale_bound ht hr.pos hm'
  norm_num at hh
  exact hh

#print axioms price_bound
#print axioms cloud

end Prompt.Slide

end Dual

end
end Landau.Sharp
