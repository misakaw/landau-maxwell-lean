module
public import Sharp.SplitHeat29TangentBlend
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

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

def qH (d : ℕ) (t : ℝ) := hotWeight t*top d t t-1/Line.cap d t
def qC (d : ℕ) (t : ℝ) := coldWeight t*low d t t-1/E d t
def bH (d : ℕ) (t : ℝ) := -qH d t+hotWeight t*(-2*Orbit.clock.u t)
def bC (d : ℕ) (t : ℝ) := -qC d t+coldWeight t*slopeC d t

theorem fitH (ht : 0 < t) (hv : 0 < Line.cap d t) (δ : ℝ) :
    hotFace d t δ (qH d t) (bH d t) =
      2*nakedH d t-hotWeight t*((top d t t)^2*Line.cap d t+
        4*(Orbit.clock.u t)^2*Line.base d t) +
        δ*(priceH d t-hotWeight t*Fh d t) := by
  have hp : 0 < hotWeight t := by unfold hotWeight; positivity
  have ha : top d t t = nakedH d t+(trialHeat t).axial t/Line.cap d t := by
    unfold top nakedH Line.top
    simp only [add_zero,add_div]
  have he := linear_face hp hv (matchH t) ha (Line.base d t) (-2*Orbit.clock.u t)
    (Vh d t) (Bh d t) (Nh d t) (Yh d t) δ (by rw [Nh];ring)
  have hx : nakedH d t*Line.cap d t = Orbit.clock.u t*H d t := by
    unfold nakedH
    linarith only [top_eq hv (Orbit.clock.u t) 0]
  rw [hx,show Orbit.clock.u t*H d t+(trialHeat t).axial t+
      -2*Orbit.clock.u t*Line.base d t =
    Orbit.clock.u t*(H d t-2*Line.base d t)+(trialHeat t).axial t by ring] at he
  rw [hotFace,bH,qH,he,priceH,hotFloor]
  ring

theorem fitC (hd : 2 ≤ d) (ht : 0 < t) (δ : ℝ) :
    coldFace d t δ (qC d t) (bC d t) =
      2*nakedC d t-coldWeight t*((low d t t)^2*E d t) +
        δ*(priceC d t-coldWeight t*Fc d t) := by
  have hp : 0 < coldWeight t := by unfold coldWeight;positivity
  have hv : 0 < E d t := Line.gap_pos hd ht
  have ha : low d t t = nakedC d t+(trialHeat t).H t/E d t := by
    unfold low nakedC Line.low E
    simp only [add_zero,add_div]
  have he := linear_face hp hv (matchC t) ha 0 (slopeC d t)
    (Vc d t) (Bc t) (Nc d t) (Yc d t) δ (by rw [Nc];ring)
  have hx : nakedC d t*E d t = Orbit.clock.u t*g d t := by
    unfold nakedC
    linarith only [BeamModel.low_eq ht d hd (Orbit.clock.u t) 0]
  simp only [hx,mul_zero,add_zero,zero_add] at he
  rw [coldFace,bC,qC,he,priceC,coldFloor]
  ring

#print axioms fitH
#print axioms fitC

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
