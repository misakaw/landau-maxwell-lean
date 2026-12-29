module
public import Sharp.Keel29Vertex
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Keel
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open BeamModel (beta)
open Vista (clock damp cap normFactor chartUnit price Strip)
variable {T t r s u v ξ δ : ℝ} {i : ℕ} {g : Grid T}
open Flex (Mat)
open Sway (Track changeCov changeVec)
open scoped Matrix MatrixOrder
variable {x z L : Space d} {k : Fin d} {Q : Mat d}
open Branch (Mesh)
open Rim (Orth orbit later)
open Trace29 (pathHeatStep pathDriftStep rotatedFamily physicalStepVariance)
variable {m : Mesh d T} {w : m.Words}
open Arch (amount time start output point spread subtract scaleAt)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d} {ε η : ℝ}
open scoped BigOperators
variable {μ : Measure (Space d)} {D : Space d} {P : Fin d → ℝ}

theorem interpolate {B : Fin d → Space d} (hp : ∑ b, P b = 1)
    (hd : ∀ c, (∑ b, P b*B b c) = D c) (F : Space d) (R : ℝ) :
    (∑ b, P b*((∑ c, B b c*F c)+R)) = (∑ c, D c*F c)+R := by
  simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hp,one_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine congrArg (· + R) (Finset.sum_congr rfl fun c _ => ?_)
  rw [← hd,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

theorem total_mix {B : Fin d → Space d} (hp : ∑ b, P b = 1)
    (hd : ∀ c, (∑ b, P b*B b c) = D c)
    (m : Mesh d T) (k : Fin d) (δ ξ : ℝ) (M : Space d) (A : m.Words → Mat d) :
    (∑ b, P b*total m k δ ξ M (B b) A) = total m k δ ξ M D A := by
  unfold total
  rw [commute P (fun b w => averaged m k w δ ξ M (B b) (A w))]
  refine Finset.expect_congr rfl fun w _ => ?_
  exact interpolate hp hd (fun b => sq (A w) (velocity m k w δ ξ M (unit b))) _

theorem transfer {p : Fin d → ℝ} (hp : ∑ b, p b = 1)
    (hn : ∀ b, 0 ≤ p b) (hk : p k = 0)
    (h : ∀ b, b ≠ k → P b ≤ η) : (∑ b, p b*P b) ≤ η := by
  have hi (b : Fin d) : p b*P b ≤ p b*η := by
    by_cases hb : b=k
    · simp [hb,hk]
    exact mul_le_mul_of_nonneg_left (h b hb) (hn b)
  refine (Finset.sum_le_sum fun b _ => hi b).trans_eq ?_
  rw [← Finset.sum_mul,hp,one_mul]

theorem total_le (hd : 2 ≤ d) (hs : Standard μ) (hδ : 0 < diffusivity μ k)
    (m : Mesh d T) (ξ : ℝ) (M : Space d) (A : m.Words → Mat d)
    (h : ∀ b, b ≠ k → total m k (diffusivity μ k) ξ M (vertex k (diffusivity μ k) b) A ≤ η) :
    total m k (diffusivity μ k) ξ M (Velocity.diagonal μ) A ≤ η := by
  obtain ⟨hn,hk,hp⟩ := allocation hd hs hδ
  rw [← total_mix (B:=vertex k (diffusivity μ k)) hp (reconstruct hd hs hδ)]
  exact transfer hp hn hk h

#print axioms total_mix
#print axioms total_le

end Keel
end
end Landau.Sharp
