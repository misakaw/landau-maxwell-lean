module
public import Sharp.ShadowLaw29Shift
public import Sharp.ShadowLaw29Approach
public import Sharp.Flux29Even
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
open Landau.Sharp.Tangent (left proc localStep)
variable {g : Grid 1} {H : ℕ → Grid 1}
open Increment (drivers pack State)
variable (E : Experiment (q+1))
open Increment (view)

theorem cont_view : Continuous (view (d:=q+1)) :=
  continuous_pi fun _ => continuous_apply _

theorem shift_observed (he : E.ContinuousPaths) (hq : 0 < q)
    (k : Fin (q+1)) (b l h : ℝ) (z x : Space (q+1)) (hx : x k = 0) :
    ∀ᵐ w ∂E.P, outcome E k b l (x+h • Shift.off k z) w =
      outcome E k b l x w + h • Shift.off k z + (h*signal E k z 1 w) • e k := by
  have hg := Flux.regular_fine (show (0:ℝ) ≤ 1 by norm_num)
  have hx' : (x+h • Shift.off k z) k = 0 := by simp [Shift.off_axis,hx]
  obtain ⟨φ,hφ,h₁⟩ := approaches E he hq hg k b l z x hx id tendsto_id
  obtain ⟨ψ,hψ,h₂⟩ := approaches E he hq hg k b l z _ hx' φ hφ
  have hc : Continuous (perturb k z h) := by
    unfold perturb
    have hv := cont_view (q:=q)
    fun_prop
  filter_upwards [h₁,h₂] with w hw hy
  have hu := (cont_view.tendsto _).comp hy
  have hv := (hc.tendsto _).comp (hw.comp hψ)
  refine tendsto_nhds_unique hu (hv.congr' (Eventually.of_forall fun n => ?_))
  exact (perturbed E k b l h z x _ w _).symm

theorem remove_units (hq : 0 < q) (k : Fin (q+1)) (b h : ℝ)
    (x z u v : Space (q+1))
    (ha : unscale k (input k b (x+z)) (x+z) 1 v =
      unscale k (input k b x) x 1 u + z + h • e k)
    (hz : z k = 0) :
    v = u+(hotScale q*h) • e k := by
  funext i
  have hi := congrFun ha i
  by_cases he : i=k
  · subst i
    simp only [unscale,↓reduceIte,input_hot,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,hz] at hi ⊢
    have hh := hotScale_pos hq
    field_simp at hi
    linarith only [hi]
  simp only [unscale,ite_eq_right he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,e,ite_eq_right (Ne.symm he),
    mul_zero,add_zero] at hi ⊢
  exact (div_left_inj₀ (coldScale_pos hq).ne').mp (by linarith only [hi])

theorem raw_shift (he : E.ContinuousPaths) (hq : 0 < q)
    (k : Fin (q+1)) (b l h : ℝ) (z x : Space (q+1)) (hx : x k = 0) :
    ∀ᵐ w ∂E.P, proc E k (2*l) (input k b (x+h • Shift.off k z)) 1 w =
      proc E k (2*l) (input k b x) 1 w + (hotScale q*(h*signal E k z 1 w)) • e k := by
  filter_upwards [shift_observed E he hq k b l h z x hx] with w hw
  exact remove_units hq k b _ x (h • Shift.off k z) _ _ hw (by simp [Shift.off_axis])

#print axioms shift_observed
#print axioms raw_shift

end ShadowLaw
end
end Landau.Sharp
