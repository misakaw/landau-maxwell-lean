module
public import Sharp.Keel29Average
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

/-- These vectors only allocate the weights in the conditional score
estimate. No change to the underlying law or its prescribed generator. -/
def vertex (k : Fin d) (δ : ℝ) (b c : Fin d) :=
  if c = k then (d:ℝ) - order d*δ else if c = b then order d*δ else 0

def share (D : Space d) (k : Fin d) (δ : ℝ) (b : Fin d) :=
  if b = k then 0 else D b/(order d*δ)

theorem allocation (hd : 2 ≤ d) (hs : Standard μ) (hδ : 0 < diffusivity μ k) :
    (∀ b, 0 ≤ share (Velocity.diagonal μ) k (diffusivity μ k) b) ∧
      share (Velocity.diagonal μ) k (diffusivity μ k) k = 0 ∧
      (∑ b, share (Velocity.diagonal μ) k (diffusivity μ k) b) = 1 := by
  have ho := order_pos hd
  have he : order d*diffusivity μ k = (d:ℝ) - Velocity.diagonal μ k := by
    rw [diffusivity,mul_div_cancel₀ _ ho.ne']
  refine ⟨fun b => ?_,by simp [share],?_⟩
  · unfold share
    split
    · exact le_rfl
    exact div_nonneg (by
      unfold Velocity.diagonal rawMoment
      exact integral_nonneg fun _ => mul_self_nonneg _) (mul_pos ho hδ).le
  have hf (b : Fin d) : share (Velocity.diagonal μ) k (diffusivity μ k) b =
      (Velocity.diagonal μ b-(if b=k then Velocity.diagonal μ k else 0))/
        (order d*diffusivity μ k) := by
    by_cases hb : b=k <;> simp [share,hb]
  simp_rw [hf]
  rw [← Finset.sum_div,Finset.sum_sub_distrib,hs.trace]
  have hp := (mul_pos ho hδ).ne'
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,he] using div_self hp

theorem reconstruct (hd : 2 ≤ d) (hs : Standard μ) (hδ : 0 < diffusivity μ k)
    (c : Fin d) :
    (∑ b, share (Velocity.diagonal μ) k (diffusivity μ k) b *
      vertex k (diffusivity μ k) b c) = Velocity.diagonal μ c := by
  have ho := order_pos hd
  obtain ⟨_,_,hp⟩ := allocation hd hs hδ
  by_cases hc : c=k
  · subst c
    simp only [vertex,↓reduceIte,← Finset.sum_mul,hp,one_mul]
    rw [diffusivity,
      mul_div_cancel₀ _ ho.ne',sub_sub_cancel]
  simp only [vertex,ite_eq_right hc,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,share]
  rw [div_mul_cancel₀ _ (mul_pos ho hδ).ne']

#print axioms allocation
#print axioms reconstruct

end Keel
end
end Landau.Sharp
