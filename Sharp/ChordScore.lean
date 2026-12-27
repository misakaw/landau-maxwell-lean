module
public import Sharp.ChordPointwise
public import Sharp.ChordBessel
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

def margin (M : ℝ → Space d) (c l : ℝ → ℝ) (A L h : ℝ)
    (i : Fin d) (w : History d) (p : Space d) : ℝ :=
  cap A L (energyOf (M - scalar c) h w (e i)) - excess c A h w p +
      excess l L h w (e i-A • p)/(A*L)

def dualTest (f : Space d → ℝ) (p : Space d → Space d) (i : Fin d)
    (x : Space d) := 2*p x i - f x ^ 2

theorem path_score (hd : 2 ≤ d) (hh : 0 < h) (hle : h ≤ 1)
    {c l : ℝ → ℝ} {M : ℝ → Space d}
    (hm : ∀ s, 0 ≤ s → ∀ i, 0 ≤ M s i)
    (hM : ∀ s, 0 ≤ s → ∀ i, M s i ≤ 2)
    (hb : ∀ s, 0 ≤ s → ∀ i, c s ≤ M s i)
    (hu : ∀ s, 0 ≤ s → ∀ i, M s i ≤ c s + l s)
    {A L : ℝ} (ha : 0 < A) (hl : 0 < L) (z : Space d) (w : History d) (i : Fin d)
    {f : Space d → ℝ} {p : Space d → Space d} {K H : ℝ}
    (hr : Remainder f p K) (hK : 0 ≤ K) (hp : ∀ x i, |p x i| ≤ H) :
    cond M h z w (dualTest f p i) ≤
      (1-Real.sqrt h)*margin M c l A L h i w (projection (cond M h z w) p) +
      loss d h K w.length + 2*Real.sqrt h*H := by
  let F := cond M h z w
  let v := projection F p
  have hx : 0 ≤ 1-Real.sqrt h := sub_nonneg.mpr (Real.sqrt_le_one.mpr hle)
  have hv : v i ≤ H := (le_abs_self _).trans (projection_bound F p hp i)
  have he : 2*v i - energyOf M h w v ≤ margin M c l A L h i w v :=
    chord_path hb hu hh.le ha hl w v i
  have hs : (1-Real.sqrt h)*energyOf M h w v ≤ F (fun x => f x^2) + loss d h K w.length :=
    sign_bessel hd hh hle hm hM z w hr hK
  unfold dualTest
  rw [Avg.sub,Avg.mul]
  change 2*v i-F (fun x => f x^2) ≤ (1-Real.sqrt h)*margin M c l A L h i w v + _ + _
  linarith only [mul_le_mul_of_nonneg_left he hx,hs,
    mul_le_mul_of_nonneg_left hv (Real.sqrt_nonneg h)]

theorem margin_mean [NeZero d] (M : ℝ → Space d) (c l : ℝ → ℝ)
    (A L h : ℝ) (i : Fin d) (P : History d → Space d) (k : ℕ) :
    paths d k (fun w => margin M c l A L h i w (P w)) =
    cap A L ((paths d k fun w => energyOf M h w (e i)) -
      (paths d k fun w => energyOf (scalar c) h w (e i))) -
      (paths d k fun w => excess c A h w (P w)) +
      (paths d k fun w => excess l L h w (e i-A • P w))/(A*L) := by
  simp only [margin,cap,energy_sub,Avg.add,Avg.sub,Avg.div,Avg.const]

#print axioms path_score

end Chord

end
end Landau.Sharp
