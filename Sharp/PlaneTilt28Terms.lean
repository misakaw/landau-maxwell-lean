module
public import Sharp.PlaneTilt28GridPos
public import Sharp.PlaneTilt28GridNeg
public import Sharp.PlaneTilt28Charge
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
variable {η : Measure (Space 2)} {j i : Fin 2}

theorem effective (hs : Sector p x y) :
    warm p x y (mode p x y) + cool p x y + p*allowance p x y ≤ 3*p := by
  have hg : 0 ≤ balance p x y (mode p x y) := by
    unfold mode
    split_ifs
    · exact validPos hs
    exact validNeg hs
  rw [← balance_eq hs.1] at hg
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hg (divisor_pos hs.1))

theorem offsets (ht : 0 < t) (hd : Domain (u t) (scale t) y)
    (hs : Standard η) (hj : scale t*y = diffusivity η j) (hi : i ≠ j) :
    u t*Blur.sideMix η j j t t/clockVar η t j = hotDebit (u t) y ∧
    u t*Blur.sideMix η j i t t/clockVar η t i = coldDebit (u t) (scale t) y := by
  obtain ⟨hh,hc,_⟩ := width_pair t hd
  have hx := hd.1
  have hp := hd.p_range.1
  obtain ⟨h₀,h₁,_⟩ := hd.positive
  have hu : u t = Real.exp (-2*t) := rfl
  constructor
  · rw [(Blur.Plane.hot_side ht hu hj).1,variance_eq,← hj,hh,hotDebit,
      Blur.Plane.w,Blur.Plane.lag,show 1-u t^2 = scale t*(1+u t) from hd.factors.1]
    field_simp
  rw [(Blur.Plane.cold_side hs ht hu hj hi).1,variance_eq,other hs hi,← hj,hc,coldDebit,
    Blur.Plane.v,show 1-u t = scale t from rfl]
  field_simp

def tiltVar (η : Measure (Space 2)) (t y : ℝ) (j i : Fin 2) (b J : ℝ) :=
  (1-scale t*y)*J + Blur.extra η (scale t*y) t j i (Blur.Plane.heat (u t)) b

theorem heading (hs : Sector (u t) (scale t) y) :
    t ≤ cutoff ∧ chi t ≤ 1/5 := by
  have hl : t ≤ cutoff :=
    scale_order.mp ((hs.1.2.1).trans_eq PlaneMix.scale_cutoff.symm)
  exact ⟨hl,(chi_mono hl).trans_eq chi_cutoff⟩

theorem penalties (ht : 0 < t) (hd : Sector (u t) (scale t) y)
    (hs : Standard η) (hj : scale t*y = diffusivity η j) (hi : i ≠ j) :
    tiltVar η t y j j (Blur.Plane.hot (u t)) (reference 0 t) ≤ (scale t)^2*hotRate (scale t) y ∧
    tiltVar η t y j i (Blur.Plane.cold (u t)) (reference 1 t) ≤ scale t*coldRate (scale t) y := by
  have hu := (heading hd).2
  have hb := Planar.beam t ht hu
  have hz : 0 ≤ 1-scale t*y := hd.1.amp_range.1
  have hδ : 0 ≤ scale t*y := hj.symm ▸ hs.diffusivity_nonneg le_rfl j
  have hh := mul_le_mul_of_nonneg_left ((caps ht hb).1.trans (capP_bound ht hu)) hz
  have hc := mul_le_mul_of_nonneg_left ((caps ht hb).2.trans (capQ_bound ht hu)) hz
  constructor
  · have he := Blur.Plane.hot_error ht (u:=u t) rfl hδ hj
    rw [show 1-u t = scale t from rfl] at he
    refine (add_le_add hh he).trans_eq ?_
    unfold hotRate capP amp
    ring
  have he := Blur.Plane.cold_error hs ht (u:=u t) rfl hδ hj hi
  refine (add_le_add hc he).trans_eq ?_
  unfold coldRate capQ amp
  ring

#print axioms effective
#print axioms penalties

end PlaneTilt

end
end Landau.Sharp
