module
public import Sharp.TriEntropy28Density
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

variable {P : TriGauss.Mat} {C : Fin n → TriGauss.Mat}

theorem score_projection (hp : P.PosDef) (Y X : Point3) (i : Fin 3) :
    ∑ j, P i j * score P Y X j = X i-Y i := by
  change (P *ᵥ (P⁻¹ *ᵥ (X-Y))) i = _
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),
    Matrix.one_mulVec,Pi.sub_apply]

theorem centered_first (hp : P.PosDef) (Y : Point3) (i : Fin 3) :
    Mean volume 0 (fun X : Point3 => (X i-Y i) * normal P Y X) := by
  have hh := Mean.sum (s:=Finset.univ) fun j _ => (score_mean_one hp Y j).scale (P i j)
  simp only [mul_zero,Finset.sum_const_zero] at hh
  apply hh.congr
  intro X
  rw [← score_projection hp Y X i,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem centered_cross (hp : P.PosDef) (Y : Point3) (i k : Fin 3) :
    Mean volume ((1:TriGauss.Mat) i k)
      (fun X : Point3 => (X i-Y i)*score P Y X k*normal P Y X) := by
  have hh := Mean.sum (s:=Finset.univ) fun j _ => (score_mean_two hp Y j k).scale (P i j)
  rw [← Matrix.mul_apply,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')] at hh
  apply hh.congr
  intro X
  rw [← score_projection hp Y X i,Finset.sum_mul,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem centered_second (hp : P.PosDef) (Y : Point3) (i : Fin 3) :
    Mean volume (P i i) (fun X : Point3 => (X i-Y i)^2*normal P Y X) := by
  have hh := Mean.sum (s:=Finset.univ) fun j _ => (centered_cross hp Y i j).scale (P i j)
  have he : (∑ j, P i j * (1:TriGauss.Mat) i j) = P i i := by simp [Matrix.one_apply]
  rw [he] at hh
  apply hh.congr
  intro X
  calc
    _ = (∑ j, P i j * score P Y X j) * ((X i-Y i) * normal P Y X) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [score_projection hp];ring

theorem uncentered (hp : P.PosDef) (Y : Point3) (i : Fin 3) :
    Mean volume (Y i ^ 2 + P i i) (fun X : Point3 => (X i)^2 * normal P Y X) := by
  have hn : Mean volume 1 (normal P Y) := ⟨normal_integrable hp Y,normal_integral hp Y⟩
  have hh := ((hn.scale (Y i ^ 2)).add (centered_second hp Y i)).add
    ((centered_first hp Y i).scale (2*Y i))
  rw [mul_one,mul_zero,add_zero] at hh
  exact hh.congr fun X => by ring

theorem second_normal (hp : P.PosDef) (Y : Point3) :
    Mean volume (r2 Y + Matrix.trace P) (fun X : Point3 => r2 X * normal P Y X) := by
  have hh := Mean.sum (s:=Finset.univ) fun i _ => uncentered hp Y i
  rw [Finset.sum_add_distrib] at hh
  apply hh.congr
  intro X
  simp only [r2,Finset.sum_mul]

theorem Proper.second_exact (h : Proper w C) (Y : Fin n → Point3) :
    Mean volume (∑ i, w i * (r2 (Y i) + Matrix.trace (C i)))
      (fun X : Point3 => r2 X * law w C Y X) := by
  have hh := Mean.sum (s:=Finset.univ) fun i _ => (second_normal (h.spd i) (Y i)).scale (w i)
  apply hh.congr
  intro X
  rw [law,density,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [kernel];ring

#print axioms second_normal
#print axioms Proper.second_exact

end TriEntropy
end
end Landau.Sharp
