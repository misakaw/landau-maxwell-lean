module
public import Sharp.ScoreChart29Units
public import Sharp.TangentSpectral28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ScoreChart
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open ShadowLaw (unscale coldScale hotScale coldScale_pos hotScale_pos input)
open Tangent (side)
open scoped Matrix BigOperators NNReal
variable {q : ℕ} {k i : Fin (q+1)} {x v y : Space (q+1)}
  {z w : Space q} {a b c l s t : ℝ}

theorem axis_shift (k : Fin (q+1)) (v y : Space (q+1)) (t : ℝ) :
    Tangent.normalize k v 1 (y+(hotScale q*t) • e k) =
      (Tangent.first k v y,Tangent.last k v y+dilation q*t) := by
  have hs : side k (y+(hotScale q*t) • e k) = side k y := by
    funext i
    simp [side,e,Ne.symm (Fin.succAbove_ne k i)]
  unfold Tangent.first Tangent.last Tangent.normalize
  simp only [hs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,↓reduceIte,dilation]
  congr 1
  ring

theorem first_eq (hq : 0 < q) (k : Fin (q+1)) (v x y : Space (q+1)) :
    transverse k (v k) x (unscale k v x 1 y) = Tangent.first k v y := by
  funext i
  have hc := coldScale_pos hq
  simp only [transverse,factor,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,unscale,
    Tangent.first,Tangent.normalize,side,ite_eq_right (Fin.succAbove_ne k i)]
  rw [add_sub_cancel_left]
  field_simp

theorem offset_eq (k : Fin (q+1)) (b : ℝ) (x : Space (q+1)) :
    Tangent.offset k (input k b x) = factor q (input k b x k) • side k x := by
  funext i
  rw [Tangent.offset,ShadowLaw.input_cold,Pi.smul_apply,smul_eq_mul,factor]
  ring

theorem euclidean (hq : 0 < q) (k : Fin (q+1)) (b : ℝ) (x y : Space (q+1)) :
    (coldScale q^2/2) *
      (r2 (side k (unscale k (input k b x) x 1 y))-r2 (side k x)) =
      ∑ i, (side k (input k b x) i*side k y i + side k y i^2/2) := by
  have hc := coldScale_pos hq
  rw [r2,r2,← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ShadowLaw.input_cold]
  simp only [unscale,side,ite_eq_right (Fin.succAbove_ne k i)]
  field_simp
  ring

theorem last_eq (hq : 0 < q) (k : Fin (q+1)) (b : ℝ) (x y : Space (q+1)) :
    axial k (input k b x k) x (unscale k (input k b x) x 1 y) =
      Tangent.last k (input k b x) y := by
  have hh := hotScale_pos hq
  rw [axial,curvature,mul_assoc _ (coldScale q^2/2),euclidean hq]
  simp only [unscale,↓reduceIte,Tangent.last,Tangent.normalize,Tangent.correction,
    mul_div_cancel₀ _ hh.ne']
  ring

#print axioms axis_shift
#print axioms first_eq
#print axioms last_eq

end ScoreChart
end
end Landau.Sharp
