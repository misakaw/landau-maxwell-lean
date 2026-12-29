module
public import Sharp.ShadowLaw29Skeleton
public import Sharp.ShiftPolar28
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
open Increment (addHeat view drift)

theorem add_shift (k : Fin (q+1)) (b l r h s : ℝ) (x z u v : Space (q+1))
    (hu : u k = 0) :
    addHeat k b l r 1 u v (x+h • Shift.off k z+(h*s) • e k) =
      addHeat k b l r 1 u v x+h • Shift.off k z+(h*(s+u ⬝ᵥ z)) • e k := by
  have he : u ⬝ᵥ e k = 0 := by simp [dotProduct,e,hu]
  have hv : u ⬝ᵥ Shift.off k z = u ⬝ᵥ z := by
    rw [Shift.off,dotProduct_sub,dotProduct_smul,he,smul_zero,sub_zero]
  funext i
  simp only [addHeat,one_smul,Pi.add_apply,Increment.drift,Pi.smul_apply,smul_eq_mul,
    dotProduct_add,dotProduct_smul,he,hv]
  ring

theorem chain_shift (k : Fin (q+1)) (b l h : ℝ) (z x : Space (q+1)) (g : Grid 1)
    (w : Records (q+1)) (N : ℕ) :
    ∃ (s : ℝ) (y : Space (q+1)),
      Draw.chain k b l z x E.brown g N w = pack 1 s y ∧
      Draw.chain k b l z (x+h • Shift.off k z) E.brown g N w =
        pack 1 s (y+h • Shift.off k z+(h*s) • e k) := by
  induction N with
  | zero => exact ⟨0,x,rfl,by simp [Draw.chain]⟩
  | succ i ih =>
    obtain ⟨s,y,hy,hz⟩ := ih
    simp only [Draw.chain,Draw.advance,hy,hz,driver_step,Increment.pack_step,one_mul,
      add_shift _ _ _ _ _ _ _ _ _ _ (spin_null _ _)]
    exact ⟨_,_,rfl,rfl⟩

def perturb (k : Fin (q+1)) (z : Space (q+1)) (h : ℝ) (X : State (q+1)) :=
  view X + h • Shift.off k z + (h*X (some none)) • e k

theorem perturbed (k : Fin (q+1)) (b l h : ℝ) (z x : Space (q+1)) (g : Grid 1)
    (w : Records (q+1)) (N : ℕ) :
    view (Draw.chain k b l z (x+h • Shift.off k z) E.brown g N w) =
      perturb k z h (Draw.chain k b l z x E.brown g N w) := by
  obtain ⟨s,y,hy,hz⟩ := chain_shift E k b l h z x g w N
  rw [hy,hz]
  rfl

#print axioms perturbed

end ShadowLaw
end
end Landau.Sharp
