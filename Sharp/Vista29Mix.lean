module
public import Sharp.Vista29Scale
public import Sharp.Vista29Predict
public import Sharp.SplitHeat29FlameTriple
public import Sharp.Sway29Route
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Vista
variable {d : ℕ}

open Dual.SplitHeat.Rectangle Dual.SplitHeat.BeamModel Landau.Dynamics Landau.Velocity.Walk
variable {t j a b δ : ℝ}
open Dual.SplitHeat
variable {w P B y v f : ℝ}

def travelTime (t : ℝ) := 2*t/scale t

theorem travelTime_range (ht : 0 < t) (hy : scale t ≤ 1/10) :
    travelTime t ∈ Ioc (0:ℝ) (211/200) := by
  have hs := positive ht
  have he := Band.elapsed ht (by linarith only [hy])
  unfold travelTime
  refine ⟨by positivity,(div_le_iff₀ hs).mpr ?_⟩
  have hn : 2+scale t+scale t^2 ≤ 211/100 := by
    linarith only [hy,pow_le_pow_left₀ hs.le hy 2]
  linarith only [he,mul_le_mul_of_nonneg_left hn hs.le]

def lead (j v y : ℝ) :=
  Real.sqrt (((10/3)*j*v*factor j/(1-y)^3)*y)

theorem lead_sq (hj : j ∈ Icc (0:ℝ) (1/3)) (hv : 0 ≤ v)
    (hy : y ∈ Icc (0:ℝ) (1/10)) :
    lead j v y ^ 2 = ((10/3)*j*v*factor j/(1-y)^3)*y := by
  have h₁ := hj.1
  have h₂ : 0 ≤ 1-j := by linarith only [hj.2]
  have h₃ := hy.1
  have h₄ : 0 ≤ 1-y := by linarith only [hy.2]
  unfold lead factor
  exact Real.sq_sqrt (by positivity)

def rateCap (j : ℝ) := 40/(39*(1+j))
def spent (δ : ℝ) := 3*δ^2/2
def mass (j v w : ℝ) := v*((1+j)*w)

theorem collect (hy : y ∈ Icc (0:ℝ) (1/10)) (hw : 0 ≤ w)
    (hj : j ∈ Icc (0:ℝ) (1/3)) (hv : v ∈ Icc (0:ℝ) (211/200))
    (hf : (1+j)*f^2 ≤ 1/(1-y)^2)
    (hδ : δ = (1+j)*y*w)
    (hB : B ≤ lead j v y*w)
    (h : P ≤ f*y*Real.sqrt (5/4*(2*1*mass j v w)) + B +
      Real.sqrt (spent δ*(2*rateCap j*mass j v w))) :
    P ≤ Flame.envelope y w := by
  have hj₀ := hj.1
  have hv₀ := hv.1
  have hm : 0 ≤ mass j v w := by unfold mass; positivity
  have hk : 0 ≤ rateCap j := by unfold rateCap; positivity
  have hr : 0 ≤ spent δ := by unfold spent; positivity
  apply Flame.triple hy hw hj hv hf (le_refl (5/4)) (le_refl (rateCap j))
    (a:=f*y*Real.sqrt (5/4*(2*1*mass j v w))) (b:=lead j v y*w)
    (c:=Real.sqrt (spent δ*(2*rateCap j*mass j v w)))
  · rw [mul_pow,Real.sq_sqrt (by positivity),mass]
    exact le_of_eq (by ring)
  · rw [mul_pow,lead_sq hj hv₀ hy]
    exact le_rfl
  · rw [Real.sq_sqrt (by positivity),spent,mass,hδ]
    exact le_of_eq (by ring)
  linarith only [h,hB]

#print axioms travelTime_range
#print axioms collect

end Vista
end
end Landau.Sharp
