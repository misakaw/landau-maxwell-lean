module
public import Sharp.ShadowLaw29Rates
public import Sharp.TangentForcing28
public import Sharp.Increment29State
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace ShadowLaw
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Tangent (base side)
open scoped Matrix BigOperators
variable {q : ℕ} {k i j : Fin (q+1)} {n N : ℕ}
    {r s t b l h θ : ℝ} {x u z v : Space (q+1)}
open Increment (turn heat drivers pack view)
open Tangent (dot angular)
variable {y : Axis (q+1) → ℝ}
open Tangent (loadStep)
variable {W U : Space (q+1)}

theorem side_scaled (hq : 0 < q) (k : Fin (q+1)) (b s : ℝ) (x W : Space (q+1)) (a : Fin q) :
    coldScale q*unscale k (input k b x) x s W (k.succAbove a) =
      side k W a+side k (input k b x) a := by
  rw [input_cold,unscale,ite_eq_right (Fin.succAbove_ne k a),mul_add,
    mul_div_cancel₀ _ (coldScale_pos hq).ne',add_comm]
  rfl

theorem hot_dot (hq : 0 < q) (k : Fin (q+1)) (b s : ℝ) (x W : Space (q+1))
    (y : Axis (q+1) → ℝ) :
    hotScale q * (spin k y ⬝ᵥ unscale k (input k b x) x s W) =
      -(Real.sqrt (2/q) * ∑ i : Fin q, dot (angular k (k.succAbove i)) y *
        (side k W i + side k (input k b x) i)) := by
  rw [dotProduct,Fin.sum_univ_succAbove _ k,spin_null,zero_mul,zero_add,Finset.mul_sum,
    Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← side_scaled hq k b s x W a,spin]
  linear_combination (dot (angular k (k.succAbove a)) y*
    unscale k (input k b x) x s W (k.succAbove a)) * cold_hot q

def physicalStep (k : Fin (q+1)) (l : ℝ) (v : Space (q+1)) (s t : ℝ)
    (W : Space (q+1)) (y : Axis (q+1) → ℝ) :=
  (t-s) • (-2*v k) • e k + loadStep k (2*l) v s W y

theorem scaled_hot (hq : 0 < q) (hs : side k U = side k W)
    (b l s t : ℝ) (x : Space (q+1)) (y : Axis (q+1) → ℝ) :
    unscale k (input k b x) x t (W+physicalStep k l (input k b x) s t U y) k =
      Increment.addHeat k b l s 1 (spin k y) (cart y) (unscale k (input k b x) x s W) k := by
  simp only [unscale,ite_true,physicalStep,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Tangent.loadStep_hot,hs,bath_rate hq,Increment.addHeat,one_smul,Increment.drift,
    Increment.diffusion,Increment.temperature,Hinge.split,e,spin_null,cart]
  have he := hot_dot hq k b s x W y
  have hn := (hotScale_pos hq).ne'
  field_simp
  linarith only [he]

theorem scaled_cold (hq : 0 < q) (k : Fin (q+1)) (b l s t : ℝ)
    (x W U : Space (q+1)) (y : Axis (q+1) → ℝ) (a : Fin q) :
    unscale k (input k b x) x t (W+physicalStep k l (input k b x) s t U y) (k.succAbove a) =
      Increment.addHeat k b l s 1 (spin k y) (cart y)
        (unscale k (input k b x) x s W) (k.succAbove a) := by
  have ha := Fin.succAbove_ne k a
  simp only [unscale,ite_eq_right ha,physicalStep,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Tangent.loadStep_cold,input_hot,Increment.addHeat,one_smul,Increment.drift,
    Increment.diffusion,Increment.temperature,Hinge.split,e,ite_eq_right ha.symm,cart,spin,
    mul_zero,zero_add,zero_mul,sub_eq_add_neg,one_mul]
  rw [← mul_assoc (Real.sqrt (2/q)) (Real.sqrt (base q)),base_cold]
  have hn := (coldScale_pos hq).ne'
  rw [← show coldScale q = Real.sqrt (2*base q) from rfl]
  field_simp
  ring

theorem scaled_step (hq : 0 < q) (hs : side k U = side k W)
    (b l s t : ℝ) (x : Space (q+1)) (y : Axis (q+1) → ℝ) :
    unscale k (input k b x) x t (W+physicalStep k l (input k b x) s t U y) =
      Increment.addHeat k b l s 1 (spin k y) (cart y) (unscale k (input k b x) x s W) := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove k i with rfl|⟨a,rfl⟩
  · exact scaled_hot hq hs _ _ _ _ _ _
  exact scaled_cold hq _ _ _ _ _ _ _ _ _ _

#print axioms hot_dot
#print axioms scaled_step

end ShadowLaw
end
end Landau.Sharp
