module
public import Sharp.TriEntropy28Support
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

theorem Proper.action_add (h : Proper w C) (Y V W : Fin n → Point3) :
    action w C Y (V+W) = action w C Y V + action w C Y W := by
  refine (((h.point Y V).add (h.point Y W)).congr
    (g:=firstTerm3 w (kernel C Y) (V+W) (field C Y)) ?_).value
  intro X
  simp only [firstTerm3,numerator,dot3,Pi.add_apply,add_mul,mul_add,Finset.sum_add_distrib]

theorem Proper.action_scale (h : Proper w C) (Y V : Fin n → Point3) (a : ℝ) :
    action w C Y (a • V) = a * action w C Y V := by
  refine (((h.point Y V).scale a).congr
    (g:=firstTerm3 w (kernel C Y) (a • V) (field C Y)) ?_).value
  intro X
  simp only [firstTerm3,numerator,dot3,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Proper.action_const (h : Proper w C) (Y : Fin n → Point3) (v : Point3) :
    action w C Y (fun _ => v) = 0 := by
  have hh := (h.drift_zero Y (fun _ => v)).scale (-1)
  rw [mul_zero] at hh
  refine (hh.congr (g:=firstTerm3 w (kernel C Y) (fun _ => v) (field C Y)) ?_).value
  intro X
  have hs := scalar_projection w (kernel C Y) (field C Y) X v (h.pos Y X)
  simp only [drift,numerator,velocityScore3,firstTerm3,hs,neg_one_mul,neg_neg,
    ← Finset.sum_mul,density]

theorem Proper.action_shift (h : Proper w C) (Y V : Fin n → Point3) (v : Point3) :
    action w C Y (fun i => V i-v) = action w C Y V := by
  change action w C Y (V + fun _ => -v) = _
  rw [h.action_add,h.action_const,add_zero]

theorem Proper.action_sub (h : Proper w C) (Y V W : Fin n → Point3) :
    action w C Y (V-W) = action w C Y V - action w C Y W := by
  conv_lhs => rw [sub_eq_add_neg,← neg_one_smul ℝ W,h.action_add,h.action_scale]
  rw [neg_one_mul,sub_eq_add_neg]

#print axioms Proper.action_shift
#print axioms Proper.action_sub

end TriEntropy
end
end Landau.Sharp
