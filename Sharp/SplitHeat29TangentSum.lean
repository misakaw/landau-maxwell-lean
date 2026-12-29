module
public import Sharp.SplitHeat29TangentVariation
public import Sharp.Coupon28Mass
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

theorem axis_val (hd : 2 ≤ d) (μ : Measure (Space d)) (k : Fin d) :
    Velocity.diagonal μ k = order d+1-order d*diffusivity μ k := by
  have hq := order_pos hd
  rw [diffusivity,mul_div_cancel₀ _ hq.ne']
  unfold order
  ring

theorem side_sum (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) :
    (∑ i ∈ Finset.univ.erase k, Velocity.diagonal μ i) = order d*diffusivity μ k := by
  have hu := Finset.add_sum_erase Finset.univ (Velocity.diagonal μ) (Finset.mem_univ k)
  rw [hs.trace,axis_val hd μ k] at hu
  linarith only [hu,show (d:ℝ) = order d+1 by simp [order] ]

theorem side_const (k : Fin d) (v : ℝ) :
    (∑ _i ∈ Finset.univ.erase k, v) = order d*v := by
  have he := Finset.add_sum_erase Finset.univ (fun _ : Fin d => v) (Finset.mem_univ k)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he ⊢
  unfold order
  linarith

theorem affine_sum (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (F : ℝ → ℝ)
    (hl : ∀ x, F x = F 0 + x*(F 1-F 0)) :
    (∑ i ∈ Finset.univ.erase k, F (Velocity.diagonal μ i)) =
      order d*F (diffusivity μ k) := by
  have he : (∑ i ∈ Finset.univ.erase k, F (Velocity.diagonal μ i)) =
      ∑ i ∈ Finset.univ.erase k, (F 0+Velocity.diagonal μ i*(F 1-F 0)) :=
    Finset.sum_congr rfl (fun i _ => hl (Velocity.diagonal μ i))
  rw [he,Finset.sum_add_distrib,side_const,← Finset.sum_mul,side_sum hd hs,hl (diffusivity μ k)]
  ring

theorem combine_affine (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) {f : Fin d → ℝ}
    {H C : ℝ} (F : ℝ → ℝ) (hot : f k = H)
    (cold : ∀ i, i ≠ k → f i = F (Velocity.diagonal μ i))
    (hl : ∀ x, F x = F 0 + x*(F 1-F 0)) (hc : F (diffusivity μ k) = C) :
    ∑ i, f i = H+order d*C := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ k),hot,← hc,← affine_sum hd hs k F hl]
  exact congrArg (H+·) (Finset.sum_congr rfl fun i hi => cold i (Finset.mem_erase.mp hi).1)

theorem bound_affine (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) {f : Fin d → ℝ}
    {H C : ℝ} (F : ℝ → ℝ) (hot : f k ≤ H)
    (cold : ∀ i, i ≠ k → f i ≤ F (Velocity.diagonal μ i))
    (hl : ∀ x, F x = F 0 + x*(F 1-F 0)) (hc : F (diffusivity μ k) = C) :
    ∑ i, f i ≤ H+order d*C := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ k),← hc,← affine_sum hd hs k F hl]
  exact add_le_add hot (Finset.sum_le_sum fun i hi => cold i (Finset.mem_erase.mp hi).1)

#print axioms side_sum
#print axioms bound_affine

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
