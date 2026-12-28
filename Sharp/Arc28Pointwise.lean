module
public import Sharp.Arc28Compatibility
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


open AngleMix

variable {N : ℕ}

def pathGrad (N : ℕ) (y a l u r : ℝ) :=
  Bayes.grad (posterior (weight N) (pathDensity N y a l u r) (pathTime N y a l u r))

theorem path_positive (ha : a ∈ Ioc (0:ℝ) (3/25)) (hx : x ∈ Ioc (0:ℝ) (3/25))
    (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N) (l u : ℝ) (X : Point2) :
    TiltMixed.Positive (weight N) (pathDensity N y a l u x) X := by
  have hp := warp_proper ha hx hy hn
  exact ⟨fun i => mul_nonneg (hp.nonneg i) ((hp.pos i).normal_pos _ _).le,
    hp.lower (pathMean N a l u x) X⟩

theorem path_posterior_smooth (ha : a ∈ Ioc (0:ℝ) (3/25)) (hx : x ∈ Ioc (0:ℝ) (3/25))
    (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N) (l u : ℝ) :
    ContDiff ℝ ∞ (posterior (weight N) (pathDensity N y a l u x) (pathTime N y a l u x)) :=
  Bayes.post_smooth (path_positive ha hx hy hn l u)
    (fun i => ((warp_proper ha hx hy hn).pos i).smooth _)
    (fun _ => (Fields.quadratic_speed _ _ _ _).smooth)

theorem pointwise (ha : a ∈ Ioc (0:ℝ) (3/25)) (hx : x ∈ Ioc (0:ℝ) (3/25))
    (hy : y ∈ Icc (0:ℝ) (3/5)) (hn : 0 < N) (l u : ℝ) (X : Point2) :
    HasDerivAt (fun q => scorePointwise (weight N) (pathDensity N y a l u) (cross N a)
        (pathScore N y a l u) q X)
      (scoreDerivativePointwise (weight N) (pathDensity N y a l u) (cross N a) (crossDot N a)
        (pathScore N y a l u) (pathTime N y a l u) (pathGrad N y a l u) x X) x := by
  have hp := warp_proper ha hx hy hn
  have hs := path_smooth hy hn hx a l u
  have hd (i : Fin (count N)) : DifferentiableAt ℝ (fun q => pathMean N a l u q i) x :=
    (hs i).2.1.differentiableAt (by simp)
  apply scorePointwise_hasDerivAt_of_score_compatibility
  · exact (path_positive ha hx hy hn l u X).pos.ne'
  · intro i
    exact normal_hasDerivAt_logSpeed (fun t => warpedP N y a t i)
      (fun t => pathMean N a l u t i) _ _ x X (hs i).1.tensor
      (hasDerivAt_pi.mp (hd i).hasDerivAt) (hp.pos i)
  · intro i j
    exact Fields.score_derivative (P:=fun q => warpedP N y a q i)
      (Y:=fun q => pathMean N a l u q i) (hp.pos i) (hs i).1 (hd i) X j
  · intro i j
    have hh := contDiff_coordinateGradient ((hp.pos i).smooth (pathMean N a l u x i)) X j
    change HasDerivAt _ (D j _ X) _ at hh
    rw [(hp.pos i).gradient] at hh
    exact hh
  · intro i j
    exact contDiff_coordinateGradient
      (Fields.quadratic_speed (warpedP N y a x i) (pathShapeDot N y a x i)
        (pathMean N a l u x i) (pathMeanDot N a l u x i)).smooth X j
  · exact path_posterior_smooth ha hx hy hn l u
  · exact fun _ _ => rfl
  intro i j
  exact hasDerivAt_pi.mp ((hs i).2.2.differentiableAt (by simp)).hasDerivAt j

#print axioms path_posterior_smooth
#print axioms pointwise

end Arc

end
end Landau.Sharp
