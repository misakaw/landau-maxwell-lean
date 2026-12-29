module
public import Sharp.Hinge29Path
public import Sharp.Hinge29Shift
public import Sharp.Vista29Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Hinge
variable {d : ℕ}

open Flex (Mat)
open Rim (Orth orbit)
open Matrix (vecMulVec)
open Roll (blade turn unit)
open scoped Matrix
variable {A B O Q : Mat d} {x u z : Space d} {i j k : Fin d}
    {a b c t h s r α : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Intrinsic
variable {T ξ l θ δ : ℝ}
open Roll (Draw Pair Sign cold coldAngle hot hotAngle)
open Branch (Word Mesh)
variable {g : Grid T} {m : Mesh d T} {w : m.Words} {n N : ℕ}
open Arch (time amount)
open Vista (hotAt coldAt normFactor)
variable {c₀ : Word g.size (Pair d)} {σ : Word g.size (Sign d)}
open Arch (start subtract unitStart scaleAt units stretch)

theorem zero_instant (d : ℕ) (ξ : ℝ) : instant d ξ 0 = 0 := by
  simp [instant,Arch.rewind,Arch.cutoff]

theorem frame_start (hd : 4 ≤ d) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (k : Fin d) (x : Space d) (T δ : ℝ) :
    frame k (δ/scale T) ξ 0 *ᵥ
        (coldAt δ T k x + offsetVec k (hotAt δ T k x) (Intrinsic.width d ξ)) =
      start T δ k x ξ := by
  have hw := (width_pos hd hξ).ne'
  funext i
  rw [frame,zero_instant,diag,Matrix.mulVec_diagonal,hotUnit,coldUnit,base_unit hd hξ]
  by_cases hi : i=k
  · subst i
    simp only [split,ite_true,hotAt,coldAt,Shift.off,offsetVec,start,unitStart,amount,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,e,mul_zero,Real.exp_zero,
      mul_one,one_mul,sub_self,zero_add]
    rw [mul_assoc,mul_div_cancel₀ _ hw]
  simp [split,hi,Ne.symm hi,coldAt,Shift.off,offsetVec,e,start,unitStart,amount,
    Intrinsic.width,div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

theorem subtract_eq (T δ ξ : ℝ) (k : Fin d) (x : Space d) :
    subtract T δ k x ξ = -offsetVec k (hotAt δ T k x) (Intrinsic.width d ξ) := by
  funext i
  by_cases hi : i=k
  · simp [subtract,offsetVec,hotAt,hi,e,Intrinsic.width,neg_div]
  simp [subtract,offsetVec,hi,Ne.symm hi,e]

theorem frame_first (hd : 4 ≤ d) (hT : 0 < T) (hξ : ξ ∈ Ioo (0:ℝ) 1)
    (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) (x : Space d) (δ : ℝ) :
    bases k g c δ ξ 0 *ᵥ
      (coldAt δ T k x + offsetVec k (hotAt δ T k x) (Intrinsic.width d ξ)) =
      Real.exp (-time ξ) • start T δ k x ξ := by
  have he : node d g 0 = 0 := (grid hd hT g).first
  rw [bases,toRaw,he,zero_instant,sub_zero,show course k g c 0 = 1 from rfl,
    one_mul,Matrix.smul_mulVec,frame_start hd hξ]

theorem frame_last (hd : 4 ≤ d) (hT : 0 < T) (hδ : δ ∈ Icc (0:ℝ) (scale T))
    (hξ : ξ ∈ Ioo (0:ℝ) 1) (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) :
    Matrix.diagonal (scaleAt k T δ ξ) * bases k g c δ ξ g.size =
      course k g c g.size := by
  have he : node d g g.size = 1 := (grid hd hT g).last
  have hf : frame k (δ/scale T) ξ 1 * course k g c g.size =
      course k g c g.size * frame k (δ/scale T) ξ 1 :=
    ((course_fixed k g c _).diag_comm _ _).symm
  have hg : frame k (δ/scale T) ξ 1 =
      Matrix.diagonal (units k (amount T δ ξ) (time ξ)) := by
    rw [frame,instant_one hd,hot_end hd hξ,cold_end hd (relative_mem hT hδ) hξ]
    rfl
  have hi : Matrix.diagonal (scaleAt k T δ ξ) *
      Matrix.diagonal (units k (amount T δ ξ) (time ξ)) = 1 := by
    ext i j
    rw [Matrix.diagonal_mul,Matrix.diagonal_apply,Matrix.one_apply]
    by_cases hij : i=j
    · subst j
      simp only [ite_true,scaleAt,Arch.stretch,inv_mul_cancel₀
        (Arch.units_pos hd (Arch.time_pos hξ) (Arch.amount_mem hT hδ hξ) k i).ne']
    simp [hij]
  rw [bases,toRaw,he,instant_one hd,sub_self,neg_zero,Real.exp_zero,one_smul,
    ← hf,hg,← mul_assoc,hi,one_mul]

#print axioms frame_first
#print axioms frame_last
#print axioms subtract_eq

end Hinge
end
end Landau.Sharp
