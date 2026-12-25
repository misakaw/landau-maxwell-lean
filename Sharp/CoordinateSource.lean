module
public import Sharp.CoordinateRate

@[expose] public section
namespace Landau.Velocity
open MeasureTheory Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000

variable {d : ℕ} {u : Space d → ℝ} (w : Channel d → ℝ) (i : Fin d)

def coordinateChannelDefect (u : Space d → ℝ) (i : Fin d)
    (c : Channel d) (x : Space d) : ℝ :=
  D i u x * (D i (X c (X c u)) x - X c (X c (D i u)) x) +
    2 * D i u x * X c u x * (D i (X c u) x - X c (D i u) x) -
      (X c (D i u) x) ^ 2

def coordinateRotationDefect (u : Space d → ℝ) (i k l : Fin d) (x : Space d) : ℝ :=
  coordinateChannelDefect (u := u) i (.inr (k,l)) x

theorem coordinate_source_channel_expansion (hu : ContDiff ℝ ∞ u) (x : Space d) :
    -coordinateLocalSource w u (logRate w u) i x / 2 =
      (D i u x)^2 + ∑ c, w c * coordinateChannelDefect u i c x := by
  let p : Space d → ℝ := D i u
  have hp : ContDiff ℝ ∞ p := smooth_D i hu
  have hLap : D i (laplace w u) x = ∑ c, w c * D i (X c (X c u)) x := by
    unfold laplace
    rw [D_sum i x Finset.univ (fun c y => w c * X c (X c u) y)]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [D_mul i x contDiff_const (smooth_X c (smooth_X c hu))]
      simp only [D_const, zero_mul, zero_add]
    · intro c _
      exact contDiff_const.mul (smooth_X c (smooth_X c hu))
  have hGamma : D i (gamma w u) x = ∑ c, w c * D i (fun y => (X c u y)^2) x := by
    unfold gamma carré
    rw [D_sum i x Finset.univ (fun c y => w c * ((X c u y) * (X c u y)))]
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [D_mul i x contDiff_const ((smooth_X c hu).mul (smooth_X c hu)),
        show (fun y => (X c u y)^2) = (fun y => X c u y * X c u y) from by funext y; ring,
        D_mul i x (smooth_X c hu) (smooth_X c hu)]
      simp only [D_const, zero_mul, zero_add]
    · intro c _
      exact contDiff_const.mul ((smooth_X c hu).mul (smooth_X c hu))
  have heuler : D i (euler u) x = euler (D i u) x + D i u x := D_euler i hu x
  have hDut : D i (logRate w u) x =
      (∑ c, w c * D i (X c (X c u)) x) +
      (∑ c, w c * D i (fun y => (X c u y)^2) x) + euler (D i u) x + D i u x := by
    unfold logRate
    simp (disch := fun_prop) only [D_add, D_const, hLap, hGamma, heuler]
    ring
  have hDpow (c : Channel d) : D i (fun y => (X c u y)^2) x =
      2 * X c u x * D i (X c u) x := by
    rw [show (fun y => (X c u y)^2) = (fun y => X c u y * X c u y) from by funext y; ring]
    rw [D_mul i x (smooth_X c hu) (smooth_X c hu)]
    ring
  have hXpow (c : Channel d) : X c (fun y => p y ^ 2) =
      fun y => 2 * p y * X c p y := by
    funext y
    rw [show (fun z => p z ^ 2) = (fun z => p z * p z) from by funext z; ring]
    rw [X_mul c hp hp]
    ring
  have hXXpow (c : Channel d) :
      X c (X c (fun y => p y ^ 2)) x =
        2 * (X c p x) ^ 2 + 2 * p x * X c (X c p) x := by
    rw [hXpow c]
    have hfun : (fun y => 2 * p y * X c p y) =
        (fun y => 2 * (p y * X c p y)) := by funext y; ring
    rw [hfun, X_scale c 2 (hp.mul (smooth_X c hp)) x,
      X_mul c hp (smooth_X c hp)]
    ring
  have heulerpow : euler (fun y => p y ^ 2) x = 2 * p x * euler p x := by
    rw [show (fun y => p y ^ 2) = (fun y => p y * p y) from by funext y; ring]
    rw [euler_mul hp hp]
    ring
  dsimp [p] at hXpow hXXpow heulerpow
  rw [coordinateLocalSource, hDut]
  unfold laplace carré
  simp_rw [hXXpow]
  simp only [hXpow, hDpow, heulerpow]
  have hc : (∑ c, w c * coordinateChannelDefect u i c x) =
      D i u x * (∑ c, w c * D i (X c (X c u)) x) +
      D i u x * (∑ c, w c * (2 * X c u x * D i (X c u) x)) -
      (∑ c, w c * (X c u x * (2 * D i u x * X c (D i u) x))) -
      (1/2:ℝ)*(∑ c, w c * (2*(X c (D i u) x)^2+
        2 * D i u x * X c (X c (D i u)) x)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold coordinateChannelDefect
    ring
  rw [hc]
  ring

#print axioms coordinate_source_channel_expansion
end
end Landau.Velocity
