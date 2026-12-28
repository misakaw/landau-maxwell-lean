module
public import Sharp.TriMoment28Correction
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open scoped Matrix
open Estimates (velocity scaleFactor)

def axial (u : ℝ) : TriGauss.Point := ![u,0,0]

def rawAxial (q : ℝ) (V W : TriGauss.Point) : TriGauss.Point := fun i =>
  (W i + axial (velocity q) i) / velocity q -
  logCorr (Estimates.width q) i * (V i - axial (q^4) i)

def rawSide (q : ℝ) (V W : TriGauss.Point) : TriGauss.Point := fun i =>
  W i / velocity q - (logCorr (Estimates.width q) i - 1 / (2*Estimates.width q)) * V i

def hotMean (q : ℝ) (V : TriGauss.Point) :=
  scaleInv (Estimates.width q) *ᵥ (V - axial (q^4))

def sideMean (s : ℝ) (V : TriGauss.Point) :=
  Real.sqrt s • (scaleInv s *ᵥ V)

def hotRate (q : ℝ) (V W : TriGauss.Point) :=
  scaleInv (Estimates.width q) *ᵥ rawAxial q V W

def sideRate (q : ℝ) (V W : TriGauss.Point) :=
  sideMean (Estimates.width q) (rawSide q V W)

def directRate (q : ℝ) (V W : TriGauss.Point) :=
  sideRate q V W 0 + (sideMean (Estimates.width q) V) 0 / 2

theorem vec_eq (q : ℝ) (w : State) : toVec (given q w).var = vec w := by
  funext i
  fin_cases i <;> rfl

theorem sideMean_zero {s : ℝ} (hs : 0 < s) (V : TriGauss.Point) :
    sideMean s V 0 = V 0 / Real.sqrt s := by
  simp [sideMean,scaleInv,Matrix.mulVec_diagonal,factorAt]
  have hx := Real.sqrt_pos.mpr hs
  field_simp
  rw [Real.sq_sqrt hs.le]

theorem sideMean_other {s : ℝ} (hs : 0 < s) (V : TriGauss.Point)
    {i : Fin 3} (hi : i ≠ 0) : sideMean s V i = V i := by
  simp [sideMean,scaleInv,Matrix.mulVec_diagonal,factorAt,hi,
    (Real.sqrt_pos.mpr hs).ne']

theorem given_c (q : ℝ) (w : State) (n : ℕ) : (given q w).c n = (n:ℝ) := rfl
theorem given_var (q : ℝ) (w : State) (n : ℕ) : (given q w).var n = w (ix n) := rfl
theorem given_u (q : ℝ) (w : State) : (given q w).u = q^4 := rfl

theorem hot_column (hw : 0 < Estimates.width q) (hv : 0 < velocity q) (w : State) :
    toVec (given q w).hotColumn =
      scaleFactor q • rawAxial q (vec w) (dvec w) := by
  funext i
  simp only [toVec,Input.hotColumn,given_c,given_width,given_speed,given_u,
    scaleFactor,Pi.smul_apply,smul_eq_mul,rawAxial]
  fin_cases i <;>
    norm_num [Input.correction,given_c,given_width,logCorr,logRate,chartDrift,
      axial,vec,dvec,given_var,ix,Fin.ofNat] <;>
    field_simp <;> ring

theorem side_column (hw : 0 < Estimates.width q) (hv : 0 < velocity q) (w : State) :
    toVec (given q w).coldColumn =
      scaleFactor q • rawSide q (vec w) (dvec w) := by
  funext i
  simp only [toVec,Input.coldColumn,given_c,given_width,given_speed,
    scaleFactor,Pi.smul_apply,smul_eq_mul,rawSide]
  fin_cases i <;>
    norm_num [logCorr,logRate,chartDrift,vec,dvec,given_var,ix,Fin.ofNat] <;>
    field_simp <;> ring

end Rotation

#print axioms Rotation.hot_column
#print axioms Rotation.side_column

end
end Landau.Sharp.TriMoment
