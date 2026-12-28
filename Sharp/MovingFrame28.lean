module
public import Landau.TwoBeams
public import Landau.TaggedScaling
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Moving

open Landau.Velocity.Atom

variable {j i k : Fin d} {v w : Space d}


/-- This measure supplies a *fixed change of coordinates* only. The
physical initial law in the projection lemma is allowed to vary. -/
def frame (j : Fin d) := (Beams.pair j).start

theorem base (j : Fin d) : diffusivity (frame j) j = 0 := by
  have he : diagonal (frame j) j = d := by
    rw [Landau.Velocity.diagonal,rawMoment,frame,Beams.integral_pair]
    simp only [Pi.neg_apply,neg_mul_neg,Beams.tip,Pi.smul_apply,smul_eq_mul,e,ite_true,mul_one,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  rw [diffusivity,he,sub_self,zero_div]

theorem other (hij : i ≠ j) : diffusivity (frame j) i = (d:ℝ)/order d := by
  have he : diagonal (frame j) i = 0 := by
    rw [Landau.Velocity.diagonal,rawMoment,frame,Beams.integral_pair]
    simp [Beams.tip,e,hij.symm]
  rw [diffusivity,he,sub_zero]

theorem width_eq (hd : 2 ≤ d) (j : Fin d) (h : ℝ) (i : Fin d) :
    width (frame j) h i = if i = j then h else Real.sqrt h := by
  by_cases hij : i = j
  · subst i; simp [width,base]
  have hn : 0 < (d:ℝ)/order d :=
    div_pos (by exact_mod_cast (show 0 < d by omega)) (order_pos hd)
  simp only [width,other hij,ite_eq_right hn.ne',ite_eq_right hij]

/-- v is the axial component of the starting point and the transverse
components divided by the square root of the time horizon. -/
def start (j : Fin d) (h : ℝ) (v : Space d) : Space d :=
  fun i => if i = j then v i else Real.sqrt h * v i

def label (j : Fin d) (h : ℝ) (z : Space d) : Space d :=
  fun i => if i = j then z i else z i / Real.sqrt h

theorem start_label (j : Fin d) (hh : 0 < h) (z : Space d) :
    start j h (label j h z) = z := by
  ext i
  by_cases hij : i = j
  · simp [start,label,hij]
  simp only [start,label,ite_eq_right hij,mul_div_cancel₀ _ (Real.sqrt_pos.mpr hh).ne']

/-- Only the narrow diffusion coefficient is divided by the horizon. -/
def data (j : Fin d) (h : ℝ) (μ : Measure (Space d)) : Space d :=
  fun i => if i = j then diffusivity μ i/h else diffusivity μ i

def temperature (j : Fin d) (h : ℝ) (w : Space d) (t : ℝ) (i : Fin d) :=
  if i = j then scaledM (frame j) h t i + thermalFactor d (h*t) * w i
  else 1 + thermalFactor d (h*t) * (w i-1)

theorem temperature_zero (j : Fin d) (w : Space d) (t : ℝ) (i : Fin d) :
    temperature j 0 w t i =
      if i = j then t*relaxationRate d + w i else w i := by
  by_cases hij : i = j
  · subst i
    simp [temperature,scaledM_zero,base,thermalFactor]
  simp [temperature,hij,thermalFactor]

theorem width_temperature (hd : 2 ≤ d) (j : Fin d) (hh : 0 < h)
    (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    width (frame j) h i ^ 2 * temperature j h (data j h μ) t i =
      h * prescribed μ (h*t) i := by
  by_cases hij : i = j
  · subst i
    rw [temperature,ite_eq_left rfl,mul_add,width_scaledM _ hh.le,width_eq hd,
      ite_eq_left rfl,data,ite_eq_left rfl,prescribed,prescribed,base]
    field_simp
    ring
  rw [width_eq hd,ite_eq_right hij,Real.sq_sqrt hh.le,temperature,ite_eq_right hij,
    data,ite_eq_right hij,prescribed]

theorem width_root (hd : 2 ≤ d) (j : Fin d) (hh : 0 < h)
    (μ : Measure (Space d)) (t : ℝ) (i : Fin d) :
    width (frame j) h i * Real.sqrt (temperature j h (data j h μ) t i) =
      Real.sqrt h * Real.sqrt (prescribed μ (h*t) i) := by
  rw [← Real.sqrt_mul hh.le,← width_temperature hd j hh,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (width_pos _ hh i).le]

#print axioms width_temperature
#print axioms temperature_zero

end Moving

end
end Landau.Sharp
