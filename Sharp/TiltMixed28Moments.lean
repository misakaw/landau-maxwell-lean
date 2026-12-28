module
public import Sharp.TiltMixed28Integrate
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

/-- For a single Gaussian component the first two entries are the
diagonal precisions. The remaining entries give the first two raw
moments of the second coordinate and the parameter score variance. -/
structure Moments where
  hot : ℝ
  cold : ℝ
  first : ℝ
  second : ℝ
  score : ℝ

structure Evaluates (ρ : Measure Ω) (f P Q X T : Ω → ℝ) (M : Moments) : Prop where
  unit : Mean ρ 1 f
  hot : Mean ρ M.hot (fun x => f x*P x^2)
  cold : Mean ρ M.cold (fun x => f x*Q x^2)
  hot_four : Mean ρ (3*M.hot^2) (fun x => f x*P x^4)
  cold_four : Mean ρ (3*M.cold^2) (fun x => f x*Q x^4)
  observed : Mean ρ 1 (fun x => f x*(X x*Q x))
  first : Mean ρ M.first (fun x => f x*X x)
  second : Mean ρ M.second (fun x => f x*X x^2)
  score : Mean ρ M.score (fun x => f x*T x^2)

def Hfour (g h : ℝ) := 1/4*g^4 + g^2*h + 3*h^2
def Cfour (q k : ℝ) := q^4 + 2*q^2*k + 3*k^2

def averaged (s l z c u v g q : ℝ) (M : Moments) : ℝ :=
  z^2*(11/8*u^2+v^2) + l^2*(8/11*M.hot + (M.cold-2*c+c^2*M.second)) - 2*l*z*c*v*M.first +
    (13/16+4/3*s)*l^2*M.score +
    z^2*(8/13*Hfour g M.hot+3/16*s*Cfour q M.cold)

variable {f P Q X T : Ω → ℝ} {M : Moments}

theorem Evaluates.hot_mean (hh : Evaluates ρ f P Q X T M) (g : ℝ) :
    Mean ρ (Hfour g M.hot) (fun x => f x*(1/2*g^2+P x^2)^2) := by
  apply ((((hh.unit.scale (1/4*g^4)).add (hh.hot.scale (g^2))).add hh.hot_four).change_value
    (show 1/4*g^4*1+g^2*M.hot+3*M.hot^2 = Hfour g M.hot by unfold Hfour;ring)).congr
  intro x
  ring

theorem Evaluates.cold_mean (hh : Evaluates ρ f P Q X T M) (q : ℝ) :
    Mean ρ (Cfour q M.cold) (fun x => f x*(q^2+Q x^2)^2) := by
  apply ((((hh.unit.scale (q^4)).add (hh.cold.scale (2*q^2))).add hh.cold_four).change_value
    (show q^4*1+2*q^2*M.cold+3*M.cold^2 = Cfour q M.cold by unfold Cfour;ring)).congr
  intro x
  ring

theorem Evaluates.average (hh : Evaluates ρ f P Q X T M) (s l z c u v g q : ℝ) :
    Mean ρ (averaged s l z c u v g q M)
      (fun x => f x*envelope s l z (c*X x) u v (T x) g q (P x) (Q x)) := by
  have hm := ((hh.cold.sub (hh.observed.scale (2*c))).add (hh.second.scale (c^2)))
  have h₁ := (hh.unit.scale (z^2*(11/8*u^2+v^2))).add
    (((hh.hot.scale (8/11)).add hm).scale (l^2))
  have h₂ := (h₁.sub (hh.first.scale (2*l*z*c*v))).add (hh.score.scale ((13/16+4/3*s)*l^2))
  have ht := h₂.add ((((hh.hot_mean g).scale (8/13)).add
    ((hh.cold_mean q).scale (3/16*s))).scale (z^2))
  exact (ht.change_value (b:=averaged s l z c u v g q M) (by unfold averaged;ring)).congr
    (fun x => by unfold envelope;ring)

#print axioms Evaluates.average

end TiltMixed

end
end Landau.Sharp
