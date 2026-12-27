module
public import Sharp.ClockAnisotropy
public import Sharp.ClockPassage
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


theorem clock_pair_dom (x y : Space d) (i : Fin d) : |x i*y i| ≤ r2 x+r2 y := by
  apply abs_le.mpr
  constructor <;> linarith only [coord_sq x i,coord_sq y i,sq_nonneg (x i-y i),
    sq_nonneg (x i+y i),r2_nonneg x,r2_nonneg y]

def clockAxisGram (μ : Measure (Space d)) (i : Fin d) (z : Space d) (a b : ℝ) :=
  clockResponse (clockAxisRate d a b) (clockAxis i z z) (clockAxisSource μ i a b)

def clockAxisMean (μ : Measure (Space d)) (i : Fin d) (a b : ℝ) :=
  clockResponse (clockAxisRate d a b) ((d:ℝ)*diagonal μ i-d) (clockAxisSource μ i a b)

def clockCoordinate (μ : Measure (Space d)) (i : Fin d) (a b : ℝ) :=
  (clockAxisMean μ i a b + ((d:ℝ)-clockDeficit μ a b)) / d

theorem clock_axis_mean (hs : Standard μ) (i : Fin d) (a b : ℝ) :
    Mean μ (clockAxisMean μ i a b) (fun z => clockAxisGram μ i z a b) := by
  have := hs.prob
  have hx : Mean μ ((d:ℝ)*diagonal μ i-d) (fun z => clockAxis i z z) := by
    simp only [clockAxis,clockDot_self,← pow_two]
    exact ((hs.mean_second i).scale (d:ℝ)).sub hs.total
  exact (hx.scale _).add (Mean.const _)

variable [NeZero d]

theorem clock_coordinate_limit (hd : 2 ≤ d) (μ : Measure (Space d)) (i : Fin d)
    (z : Space d) (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => clockObs μ z a b (fun x y => x i*y i) n (n+1)) refineNat
      (𝓝 ((clockAxisGram μ i z a b + clockGram μ z a b) / d)) := by
  have hq := order_pos hd
  have hd' : (d:ℝ) ≠ 0 := by positivity
  have hL : 0 < clockAxisRate d a b := by unfold clockAxisRate; positivity
  have hs := clockObs_limit μ z a b (clockAxis i) (D := 4*a*b) hL
    (clockAxisSource_cont μ i a b) (fun r hr => clock_axis_jump hd μ i a b hr)
  refine ((hs.add (clockProduct_limit hd μ z ha hb)).div_const (d:ℝ)).congr ?_
  intro n
  let X := clockSample μ z a n (n+1)
  let Y := clockSample μ z b n (n+1)
  have hp : Past (n+1) (fun w => (X w,Y w)) :=
    (iterate_past _ _ _).pair (iterate_past _ _ _)
  have hi := (hp.comp fun p => clockAxis i p.1 p.2).int
  have hj := (hp.comp fun p => clockDot p.1 p.2).int
  unfold clockObs clockProduct
  rw [← integral_add hi hj,← integral_div]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  dsimp only [clockAxis,X,Y]
  rw [sub_add_cancel,mul_div_cancel_left₀ _ hd']

theorem clock_coordinate_mean (E : Experiment d) (hv : MomentFlow ν) (he : ν 0 = μ)
    (ha : 0 < a) (hb : 0 < b) (i : Fin d) :
    Mean (E.P.prod μ) (clockCoordinate μ i a b)
      (fun p => clockPosition E μ a p i * clockPosition E μ b p i) := by
  have hs : Standard μ := he ▸ hv.normal 0 le_rfl
  exact clock_pass (f := fun _ x y => x i*y i) E hv he ha hb (fun _ => by fun_prop)
    (fun z x y => (clock_pair_dom x y i).trans (le_add_of_nonneg_right (r2_nonneg _)))
    (fun z => clock_coordinate_limit hv.dim μ i z ha hb)
    (((clock_axis_mean hs i a b).add (clock_gram_mean hs a b)).div (d:ℝ))
    ((clock_mem E hv he ha i).integrable_mul (clock_mem E hv he hb i))

#print axioms clock_coordinate_mean

end
end Landau.Sharp
