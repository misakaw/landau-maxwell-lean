module
public import Sharp.Rim29Heat
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rim
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Branch Stage Roll
open Flex (Mat)
open Trace29 (rotatedDiag rotatedFamily)
open scoped Matrix BigOperators
variable {μ : Measure (Space d)} {T r t h s : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {A B : Mat d} {g : Grid T}
open Trace29 (pathHeatStep pathDriftStep physicalStepVariance rotatedPerturbation)
open BeamModel (beta)
variable {δ θ : ℝ} {a : Space d}
open Sway (Track)
open scoped MatrixOrder
variable {O : Fin g.size → Mat d}

def C (k : Fin d) (g : Grid T) (δ : ℝ) (a : Space d) (O : Fin g.size → Mat d) (θ : ℝ) :=
  (scale T ^2)⁻¹ • rotatedFamily O (variance k g δ a θ)

def P (g : Grid T) (a : Space d) (O : Fin g.size → Mat d) :=
  (scale T ^2)⁻¹ • rotatedPerturbation O (drift d g) a

theorem affine (g : Grid T) (δ : ℝ) (O : Fin g.size → Mat d) (θ : ℝ) (ha : a k = 0) :
    C k g δ a O θ = θ • P g a O + C k g δ a O 0 := by
  rw [C,C,P,smul_comm θ,← smul_add,rotatedPerturbation,rotatedFamily,rotatedFamily]
  conv_rhs => rw [Finset.smul_sum,← Finset.sum_add_distrib]
  refine congrArg ((scale T ^2)⁻¹ • ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [Trace29.rotatedDiag_linear]
  refine congrArg (rotatedDiag _) (funext fun b => ?_)
  by_cases hb : b = k
  · simp [variance,physicalStepVariance,hb,ha]
  simp only [variance,physicalStepVariance,ite_eq_right hb]
  ring

theorem symmetric (g : Grid T) (a : Space d) (O : Fin g.size → Mat d) :
    (P g a O).IsSymm := by
  show (P g a O)ᵀ = _
  simp only [P,rotatedPerturbation,Matrix.transpose_smul,Matrix.transpose_sum,
    Trace29.rotatedDiag_symmetric]

theorem derivative (g : Grid T) (δ : ℝ) (O : Fin g.size → Mat d)
    (θ : ℝ) (ha : a k = 0) :
    Flex.HasMatDerivAt (C k g δ a O) (P g a O) θ := by
  intro i j
  have he : (fun t => C k g δ a O t i j) =
      fun t => t*(P g a O i j) + C k g δ a O 0 i j := by
    funext t
    rw [affine g δ O t ha,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [he]
  simpa only [one_mul] using
    (((hasDerivAt_id' θ).mul_const (P g a O i j)).add_const (C k g δ a O 0 i j))

theorem step_lower (hd : 2 ≤ d) (hδ : δ ∈ Icc (0:ℝ) (1/10))
    (ha : ∀ b, |a b| ≤ δ) (hθ : θ ∈ Ioo (-1:ℝ) 2)
    (k : Fin d) (g : Grid T) (i : Fin g.size) (b : Fin d) :
    weight g i - (1-δ)*drift d g i ≤ variance k g δ a θ i b := by
  rw [variance,physicalStepVariance]
  split
  · exact le_rfl
  have ht : |θ| ≤ 2 := abs_le.mpr ⟨by linarith [hθ.1],hθ.2.le⟩
  have hl : -(2*δ) ≤ θ * a b := by
    refine (abs_le.mp (show |θ*a b| ≤ 2*δ from ?_)).1
    rw [abs_mul]
    exact mul_le_mul ht (ha b) (abs_nonneg _) zero_le_two
  have hp : 0 ≤ (1-δ)+beta d*(1-δ)+θ*a b := by
    have hu := mul_nonneg (BeamModel.j_pos hd).le (show 0 ≤ 1-δ by linarith [hδ.2])
    linarith only [hu,hl,hδ.2]
  linarith only [mul_nonneg hp (drift_bounds hd g i).1]

theorem pos (hd : 2 ≤ d) (ht : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (1/10))
    (ha : ∀ b, |a b| ≤ δ) (hθ : θ ∈ Ioo (-1:ℝ) 2)
    (k : Fin d) (hO : ∀ i, Orth (O i)) : (C k g δ a O θ).PosDef := by
  have hb : 0 < bandClock d δ T := by
    rw [Chord.band_expansion]
    exact add_pos_of_pos_of_nonneg (Flux.base_pos hd ht)
      (mul_nonneg hδ.1 (Chord.drift_pos hd ht).le)
  have hh := Trace29.physical_path_band_floor O k (weight g) (drift d g) δ (beta d) θ a T
    hO (weight_total g) (drift_total hd g) (step_lower hd hδ ha hθ k g)
  have hu := Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hh) (Matrix.PosDef.one.smul hb)
  rw [sub_add_cancel] at hu
  exact hu.smul (inv_pos.mpr (sq_pos_of_pos (scale_range ht).1))

#print axioms derivative
#print axioms pos

end Rim
end
end Landau.Sharp
