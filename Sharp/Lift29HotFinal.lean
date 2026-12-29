module
public import Sharp.Lift29HotActual
public import Sharp.Lift29HotTile
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {ι : Type*} [Fintype ι] {B : Cloud ι d} {A : Scheme d}
    {G : Profile} {C L : ℝ → ℝ} {W V : ι → ℝ → Form d}


def cost (r T δ : ℝ) :=
  r*δ*(T/2+(2*Real.exp (-2*T)-2)*T+(1-Real.exp (-2*T))/2)

def amountAt (A : Scheme d) (k : Fin d) (T : ℝ) :=
  A.p T k*Real.exp (-2*T)

def paths (A : Scheme d) (k : Fin d) (T : ℝ) (B : Cloud ι d)
    (W : ι → ℝ → Form d) :=
  fun i => tile A k (B.z i) (amountAt A k T) (W i)

theorem coef_one (hr : 0 < A.p T k) : coef A k (amountAt A k T) T = 1 := by
  rw [coef,amountAt,mul_assoc (A.p T k),mul_comm (Real.exp (-2*T)),exp_pair]
  field_simp

theorem paths_last (hr : 0 < A.p T k) (B : Cloud ι d) (W : ι → ℝ → Form d)
    (i : ι) : (paths A k T B W i).W T = W i T := by
  simp only [paths,tile,coef_one hr,one_smul]

theorem paths_paid (hr : 0 < A.p T k) (x : Space d) :
    outlay (amountAt A k T) (transverse k x) (coef A k (amountAt A k T)) T =
      cost (A.p T k) T (transverse k x) := by
  rw [outlay,coef_one hr,amountAt,cost]
  linear_combination A.p T k*transverse k x*(1/2-3*T/2) * exp_pair T

theorem paths_total [NeZero d] (h : Laws W B k T) (hd : 2 ≤ d) (hs : Standard B.start)
    (ht : 0 < T) (hr : 0 < A.p T k) :
    hotMoment B k T (paths A k T B W) = T*Real.exp (-2*T)*diffusivity B.start k ∧
    2*signed B k T (paths A k T B W) (tagLogKernel B 0 T) = cross B k T W ∧
    paid B T (paths A k T B W) = cost (A.p T k) T (diffusivity B.start k) := by
  refine ⟨?_,?_,?_⟩
  · simp only [hotMoment,paths_last hr,h.hot hd hs ht.le]
    rw [← transverse_sum hd hs,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [signed,paths_last hr,cross]
  · simp only [paid,paths,tile,paths_paid hr]
    rw [← transverse_sum hd hs]
    simp only [cost,Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring

#print axioms paths_total

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
