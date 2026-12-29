module
public import Sharp.SplitHeat29TangentSum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

theorem label_mean (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) :
    avg (fun i => if i=k then 0 else Velocity.diagonal μ i) =
      diffusivity μ k/Axial.n (order d) := by
  have hq := order_pos hd
  let f := fun i => if i=k then 0 else Velocity.diagonal μ i
  have ha : ∑ i ∈ Finset.univ.erase k, f i = order d*diffusivity μ k := by
    rw [← side_sum hd hs]
    exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
  change (∑ i, f i)/(d:ℝ) = _
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ k),ha,show f k = 0 by simp [f],
    show (d:ℝ) = order d+1 by simp [order] ]
  unfold Axial.n
  field_simp
  ring

theorem hot_J (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (s : ℝ) :
    Ray.Jpool μ k s k = Jh d s*diffusivity μ k := by
  rw [Ray.Jpool,label_mean hd hs,Jh,ite_eq_left rfl]
  ring

theorem cold_J (hd : 2 ≤ d) (hs : Standard μ) (hi : i ≠ k) (s : ℝ) :
    Ray.Jpool μ k s i = Jh d s*diffusivity μ k+
      Real.exp (-(fast d)*s)*Velocity.diagonal μ i := by
  rw [Ray.Jpool,label_mean hd hs,Jh,ite_eq_right hi]
  ring

theorem Jc_eq (hd : 2 ≤ d) (s : ℝ) :
    Jh d s+Real.exp (-(fast d)*s) = Jc d s := by
  have hn := n_pos hd
  rw [Jc]
  have he : (1+beta d)*Jh d s = Real.exp (-2*s)-Real.exp (-(fast d)*s) :=
    mul_div_cancel₀ _ hn.ne'
  linarith

theorem label_dot (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (s x y : ℝ) :
    (∑ i, axis k x y i * Ray.Jpool μ k s i) =
      x*(Jh d s*diffusivity μ k)+order d*(y*(Jc d s*diffusivity μ k)) := by
  refine combine_affine hd hs k (fun z =>
    y*(Jh d s*diffusivity μ k+Real.exp (-(fast d)*s)*z)) ?_ ?_ ?_ ?_
  · rw [axis,ite_eq_left rfl,hot_J hd hs]
  · intro i hi
    rw [axis,ite_eq_right hi,cold_J hd hs hi]
  · intro x;ring
  rw [← Jc_eq hd]
  ring

#print axioms label_dot

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
