module
public import Sharp.SplitHeat29TangentFit
public import Sharp.SplitHeat29TangentBook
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

def tilt (k : Fin d) (t : ℝ) := axis k (qH d t) (qC d t)
def bias (k : Fin d) (t : ℝ) := axis k (bH d t) (bC d t)

theorem invoice (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (ht : 0 < t) :
    book d t (diffusivity μ k) t+
      (∑ i, entry μ k t ((gauge t (diffusivity μ k)).shift k t) (target k t)
        (tilt k t) (bias k t) i) =
      BeamModel.principal d t (Orbit.clock.u t)+BeamModel.allowance d t t+
        diffusivity μ k*(price d t+1/100/t) := by
  rw [tilt,bias,entry_sum hd hs,fitH ht (cap_positive hd ht),fitC hd ht,
    book,path_top,correction_top d ht,account_top,price]
  unfold baseValue BeamModel.principal top low nakedH nakedC
  ring

theorem adjusted_sum (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (ht : 0 < t)
    (I : Space d) :
    let δ := diffusivity μ k
    let h := (gauge t δ).shift k t
    book d t δ t+
      balance (adjusted (prescribed μ t) (Orbit.clock.u t) h) (target k t)
        (tilt k t) (bias k t) I (clockTemp μ t) (meanSq μ t) (Orbit.clock.u t) -
      Ray.response μ k t (tilt k t) (bias k t) -
      2*Orbit.clock.u t*Orbit.toll k (clockTemp μ t) (meanSq μ t) (tilt k t) (bias k t) -
      (∑ i, 2*h i*I i) =
      BeamModel.principal d t (Orbit.clock.u t)+BeamModel.allowance d t t+
        δ*(price d t+1/100/t) - 2*δ*t*I k := by
  dsimp only
  have he := row_sum hd hs ht k ((gauge t (diffusivity μ k)).shift k t)
    (target k t) (tilt k t) (bias k t) I
  rw [info_sum] at he
  linarith only [he,invoice hd hs k ht]

#print axioms adjusted_sum

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
