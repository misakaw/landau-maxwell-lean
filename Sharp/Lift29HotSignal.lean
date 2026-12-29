module
public import Sharp.Lift29HotEquation
public import Sharp.Poly28Coord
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

variable {ι : Type*} [Fintype ι] (B : Module.Basis ι ℝ (Trial d n))
    {M' : ℝ → Space d}

abbrev DualTest (ι : Type*) [Fintype ι] := (ι → ℝ) →L[ℝ] ℝ

def signal (k : Fin d) (z : Space d) (μ : Measure (Space d)) : DualTest ι :=
  ∑ i, (2/order d*(∫ x, twist k z (B i).val x ∂μ)) •
    (ContinuousLinearMap.proj i : DualTest ι)

theorem signal_cont (h : Law M' ν) (k : Fin d) (z : Space d) :
    ContinuousOn (fun t => signal B k z (ν t)) (Icc 0 T) := by
  apply continuousOn_finsetSum
  intro i _
  exact (continuousOn_const.mul ((h.continuous (twist_poly k z (trial_poly (B i)))).mono
    (show Icc 0 T ⊆ Ici 0 from fun _ hu => hu.1))).smul continuousOn_const

def twirl (n : ℕ) (k : Fin d) (z : Space d) : Module.End ℝ (Trial d n) :=
  ∑ i, z i • opR n i k

theorem twirl_val (k : Fin d) (z : Space d) (p : Trial d n) :
    (twirl n k z p).val = twist k z p.val := by
  funext x
  simp only [twirl,LinearMap.sum_apply,LinearMap.smul_apply,trial_sum,Submodule.coe_smul,
    Pi.smul_apply,smul_eq_mul,opR_val,twist]

theorem signal_apply (h : Law M' ν) (ht : 0 ≤ t) (k : Fin d) (z : Space d)
    (p : Trial d n) :
    signal B k z (ν t) (B.equivFun p) = 2/order d*(∫ x, twist k z p.val x ∂ν t) := by
  have hh (x) : twist k z p.val x =
      ∑ i, B.equivFun p i * twist k z (B i).val x := by
    have hu := congrArg (fun v => (twirl n k z v).val x) (B.sum_equivFun p)
    simp only [map_sum,map_smul,trial_sum,Submodule.coe_smul,
      Pi.smul_apply,smul_eq_mul,twirl_val] at hu
    exact hu.symm
  simp only [signal,_root_.sum_apply,_root_.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul,hh]
  rw [integral_finsetSum _ (fun i _ =>
    (h.integrable (twist_poly k z (trial_poly (B i))) t ht).const_mul (B.equivFun p i)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  ring

def drift (M : Space d) : DualTest ι →L[ℝ] DualTest ι :=
  (ContinuousLinearMap.compL ℝ (ι → ℝ) (ι → ℝ) ℝ).flip (conjugate B (op n M))

theorem drift_cont (hM : ∀ i, ContinuousOn (fun t => M' t i) (Icc 0 T)) :
    ContinuousOn (fun t => drift B (M' t)) (Icc 0 T) := by
  have hh := (conjugate_cont B hM).neg
  change ContinuousOn (fun t => -conjugate B (-op n (M' t))) (Icc 0 T) at hh
  simp only [map_neg (conjugate B),neg_neg] at hh
  exact ((ContinuousLinearMap.compL ℝ (ι → ℝ) (ι → ℝ) ℝ).flip.continuous).comp_continuousOn hh

#print axioms signal_apply
#print axioms drift_cont

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
