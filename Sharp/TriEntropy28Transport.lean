module
public import Sharp.TriEntropy28Density
public import Sharp.TriEntropy28Minorant
public import Landau.SourceIntegral
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

variable {C : Fin n → TriGauss.Mat}

def rowTerm (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat) (Y : Fin n → Point3)
    (i : Fin n) (X : Point3) :=
  w i * kernel C Y i X * Real.log (law w C Y X)

theorem Proper.term (h : Proper w C) (Y : Fin n → Point3) (i : Fin n) :
    Integrable (rowTerm w C Y i) := by
  have hi : Continuous (rowTerm w C Y i) :=
    (continuous_const.mul ((h.regular Y).smooth i).continuous).mul
      ((h.smooth Y).continuous.log (fun X => (h.pos Y X).ne'))
  apply (h.entropy_integrable Y).mono hi.aestronglyMeasurable
  filter_upwards with X
  have hn (j : Fin n) : 0 ≤ w j*kernel C Y j X :=
    mul_nonneg (h.wt j) (normal_pos (h.spd j) _ _).le
  have hu : w i * kernel C Y i X ≤ law w C Y X :=
    Finset.single_le_sum (f:=fun j => w j*kernel C Y j X) (fun j _ => hn j) (Finset.mem_univ i)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,rowTerm,entropyIntegrand,abs_mul,
    abs_mul (law _ _ _ _),abs_of_pos (h.pos Y X),abs_of_nonneg (hn i)]
  exact mul_le_mul_of_nonneg_right hu (abs_nonneg _)

theorem shifted_rows_eq (w : Fin n → ℝ) (C : Fin n → TriGauss.Mat)
    (Y V : Fin n → Point3) (t : ℝ) (X : Point3) :
    shiftedRows w C Y V t X =
      ∑ i, rowTerm w C (translated Y V t) i (X+t • V i) := by
  apply Finset.sum_congr rfl
  intro i _
  have he : kernel C (translated Y V t) i (X+t • V i) = kernel C Y i X := by
    simp only [kernel,normal,translated,add_sub_add_right_eq_sub]
  rw [rowTerm,he]

theorem Proper.transport (h : Proper w C) (Y V : Fin n → Point3) (t : ℝ) :
    Mean volume (entropy w C (translated Y V t)) (shiftedRows w C Y V t) := by
  let W := translated Y V t
  have hs (i : Fin n) :
      Mean volume (∫ X, rowTerm w C W i X) (fun X => rowTerm w C W i (X+t • V i)) :=
    ⟨(h.term W i).comp_add_right _,integral_add_right_eq_self (rowTerm w C W i) _⟩
  have he : entropy w C W = ∑ i, ∫ X, rowTerm w C W i X := by
    rw [← integral_finsetSum _ (fun i _ => h.term W i)]
    apply integral_congr_ae
    filter_upwards with X
    unfold rowTerm entropyIntegrand
    rw [← Finset.sum_mul]
    rfl
  rw [he]
  exact (Mean.sum (s:=Finset.univ) (fun i _ => hs i)).congr
    (fun X => (shifted_rows_eq w C Y V t X).symm)

theorem Proper.drift_zero (h : Proper w C) (Y V : Fin n → Point3) :
    Mean volume 0 (drift w C Y V) := by
  have hc (i : Fin n) : Mean volume 0
      (fun X => w i * kernel C Y i X * velocityScore3 V (field C Y) i X) := by
    have ht := Mean.sum (s:=Finset.univ) (fun j _ =>
      (score_mean_one (h.spd i) (Y i) j).scale (w i*V i j))
    simp only [mul_zero,Finset.sum_const_zero] at ht
    apply ht.congr
    intro X
    simp only [kernel,velocityScore3,field,dot3,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have he := Mean.sum (s:=Finset.univ) (fun i _ => hc i)
  rw [Finset.sum_const_zero] at he
  exact he

#print axioms Proper.transport
#print axioms Proper.drift_zero

end TriEntropy
end
end Landau.Sharp
