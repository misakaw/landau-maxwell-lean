module
public import Sharp.TiltMixed28Labels
public import Sharp.TiltMixed28Moments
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


/-- Quantities of one rotation path before averaging over labels.
The conditional mean in coordinate two is -a*g + b*s*z*q.
The time score variance is a quadratic form in a and b*z, plus cov. -/
structure Angular where
  u : ℝ
  v : ℝ
  g : ℝ
  q : ℝ
  hot : ℝ
  cold : ℝ
  noiseVar : ℝ
  aa : ℝ
  az : ℝ
  zz : ℝ
  cov : ℝ

def Angular.component (B : Angular) (s b a z : ℝ) : Moments :=
  ⟨B.hot,B.cold,-a*B.g+b*s*z*B.q,B.noiseVar+(-a*B.g+b*s*z*B.q)^2,
    B.aa*a^2+B.az*(a*(b*z))+B.zz*(b*z)^2+B.cov⟩

def Angular.variance (B : Angular) (s b D y : ℝ) :=
  B.noiseVar+D*B.g^2+b^2*s^2*y*B.q^2

def Angular.time (B : Angular) (b D y : ℝ) :=
  B.aa*D+B.zz*b^2*y+B.cov

def Angular.cost (B : Angular) (s l b c D y : ℝ) :=
  11/8*B.u^2+B.v^2 + (8/11*B.hot+(B.cold-2*c+c^2*B.variance s b D y)) -
  2*l*c*B.v*b*s*B.q + (13/16+4/3*s)*B.time b D y +
  (8/13*Hfour B.g B.hot+3/16*s*Cfour B.q B.cold)

variable {m : ℕ} {p A Z : Fin m → ℝ} {D y l : ℝ}

theorem Labels.reduce (hh : Labels p A Z D y) (f : Fin m → ℝ)
    (c U V W : ℝ) (h : ∀ i, f i = c+U*(A i)^2+V*(Z i)^2+W*(A i*Z i)) :
    ∑ i, p i*f i = c+U*D+V*y := by
  calc
    _ = c*∑ i, p i + U*(∑ i, p i*(A i)^2) +
        V*(∑ i, p i*(Z i)^2) + W*(∑ i, p i*(A i*Z i)) := by
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [h i];ring
    _ = _ := by rw [hh.mass,hh.first,hh.side,hh.cross];ring

theorem Labels.angular (hh : Labels p A Z D y) (hl : l^2 = y)
    (B : Angular) (s b c : ℝ) :
    ∑ i, p i*averaged s l (Z i) c B.u B.v B.g B.q (B.component s b (A i) (Z i)) =
      y*B.cost s l b c D y := by
  let k := 13/16+4/3*s
  let c₀ := l^2*(8/11*B.hot+B.cold-2*c+c^2*B.noiseVar+k*B.cov)
  let ca := l^2*(c^2*B.g^2+k*B.aa)
  let cz := 11/8*B.u^2+B.v^2 + 8/13*Hfour B.g B.hot+3/16*s*Cfour B.q B.cold +
    l^2*(c^2*b^2*s^2*B.q^2+k*B.zz*b^2)-2*l*c*B.v*b*s*B.q
  let caZ := l^2*(k*B.az*b-2*c^2*B.g*b*s*B.q)+2*l*c*B.v*B.g
  refine (hh.reduce _ c₀ ca cz caZ ?_).trans ?_
  · intro i
    unfold averaged Angular.component c₀ ca cz caZ k
    dsimp only
    ring
  unfold c₀ ca cz k Angular.cost Angular.time Angular.variance
  rw [← hl]
  ring

#print axioms Labels.angular

end TiltMixed

end
end Landau.Sharp
