module
public import Sharp.SplitHeat29LineLinear
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

open Delta.Axes (expRem3 expRem3_tendsto exp_eq_taylor3)

theorem identity_H (hd : 2 ≤ d) (t : ℝ) :
    H d t = 2*(order d+1)*(Real.exp (-4*t)-Real.exp (-(4*Axial.n (order d))*t)) := by
  have hq := order_pos hd
  rw [H,Line.base,massB,unit_eq,sq,← Real.exp_add,
    show -2*t + -2*t = -4*t by ring,g,speed,thermalFactor,rel_eq hd]
  have he : order d * (2*Axial.n (order d)) = 2*(order d+1) := by
    unfold Axial.n
    field_simp
  rw [← mul_assoc (order d),he]
  ring

theorem cubic (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    (t*H d t-Line.cap d t)/t^3 =
      (order d+1)*expRem3 4 t-order d*expRem3 (4*Axial.n (order d)) t+
      16*(order d+1)*(1-(Axial.n (order d))^2)+
        2*(order d+1)*t*(expRem3 4 t-expRem3 (4*Axial.n (order d)) t) := by
  rw [identity_H hd,Line.cap,Axial.cap,unit_eq,sq,← Real.exp_add,
    show -2*t + -2*t = -4*t by ring,thermalFactor,rel_eq hd,
    exp_eq_taylor3 (k:=4) ht.ne',exp_eq_taylor3 (k:=4*Axial.n (order d)) ht.ne']
  have hq := order_pos hd
  generalize expRem3 4 t = x
  generalize expRem3 (4*Axial.n (order d)) t = y
  unfold Axial.n
  field_simp
  ring

theorem hot_gap (hd : 2 ≤ d) :
    Tendsto (fun t => (t*H d t-Line.cap d t)/t^3) (𝓝[>] (0:ℝ))
      (𝓝 (-16*Axial.n (order d)*(Axial.n (order d)+1)/3)) := by
  have hx := expRem3_tendsto 4
  have hy := expRem3_tendsto (4*Axial.n (order d))
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hz := ((((hx.const_mul (order d+1)).sub (hy.const_mul (order d))).add_const
    (16*(order d+1)*(1-(Axial.n (order d))^2))).add
      ((ht.const_mul (2*(order d+1))).mul (hx.sub hy)))
  have he : (order d+1)*(-(4:ℝ)^3/6)-order d*(-(4*Axial.n (order d))^3/6)+
      16*(order d+1)*(1-(Axial.n (order d))^2)+
      2*(order d+1)*0*(-(4:ℝ)^3/6-(-(4*Axial.n (order d))^3/6)) =
      -16*Axial.n (order d)*(Axial.n (order d)+1)/3 := by
    have hq := order_pos hd
    unfold Axial.n
    field_simp
    ring
  rw [he] at hz
  refine hz.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (cubic hd ht).symm

#print axioms hot_gap

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
