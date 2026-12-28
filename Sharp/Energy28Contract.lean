module
public import Sharp.Energy28Core
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

variable {n m l : ℕ} {f g : Space d → ℝ} {i j : Fin d}

def contract (U : Bundle μ) (x : Space d) (i : Fin d) :=
  U (.inl i) x + ∑ j, (U (.inr (j,i)) x - U (.inr (i,j)) x) * x j

theorem contract_eq (U : Bundle μ) (f : Space d → ℝ) (x : Space d) :
    (∑ i, contract U x i * D i f x) = ∑ c : Channel d, X c f x * U c x := by
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [contract,add_mul,Finset.sum_add_distrib,Finset.sum_mul,sub_mul,
    Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [Finset.sum_comm (f:=fun i j => U (.inr (j,i)) x * x j * D i f x),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = (x i * D j f x - x j * D i f x) * U (.inr (i,j)) x
  ring

theorem contract_pair (U : Bundle μ) (hf : ∀ c : Channel d, MemLp (X c f) 2 μ) :
    (∫ x, ∑ i, contract U x i * D i f x ∂μ) = pair U f := by
  simp_rw [contract_eq]
  exact integral_finsetSum _ fun c _ => (hf c).integrable_mul (Lp.memLp _)

theorem Tails.exp_lp (h : Tails μ) (a : ℝ) :
    MemLp (fun v => Real.exp (a * ‖v‖)) 2 μ := by
  refine (memLp_two_iff_integrable_sq (by fun_prop)).mpr ?_
  simpa only [sq,← Real.exp_add, add_mul] using
    (show Integrable (fun v => Real.exp ((a+a) * ‖v‖)) μ from h.exp (a+a))

theorem Tails.coord_exp (h : Tails μ) (i : Fin d) (a : ℝ) :
    MemLp (fun v => v i * Real.exp (a * ‖v‖)) 2 μ := by
  refine (h.exp_lp (1+a)).mono' (by fun_prop) (ae_of_all _ fun v => ?_)
  rw [Real.norm_eq_abs,abs_mul,Real.abs_exp,add_mul,one_mul,Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have hv : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v i
  exact hv.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))

theorem Tails.contract_int (h : Tails μ) (U : Bundle μ) (i : Fin d) (a : ℝ) :
    Integrable (fun x => contract U x i * Real.exp (a * ‖x‖)) μ := by
  have hg (j : Fin d) := ((Lp.memLp (U (.inr (j,i)))).sub
    (Lp.memLp (U (.inr (i,j))))).integrable_mul (h.coord_exp j a)
  simp only [contract,add_mul,Finset.sum_mul,mul_assoc]
  exact ((Lp.memLp (U (.inl i))).integrable_mul (h.exp_lp a)).add
    (integrable_finsetSum _ fun j _ => hg j)

theorem Tails.contract_meas (h : Tails μ) (U : Bundle μ) (i : Fin d) :
    AEStronglyMeasurable (fun x => contract U x i) μ := by
  simpa only [zero_mul,Real.exp_zero,mul_one] using (h.contract_int U i 0).aestronglyMeasurable

theorem Tails.contract_exp (h : Tails μ) (U : Bundle μ) (i : Fin d) (a : ℝ) :
    Integrable (fun x => |contract U x i| * Real.exp (a * ‖x‖)) μ := by
  simpa only [abs_mul,Real.abs_exp] using (h.contract_int U i a).abs

#print axioms contract_pair
#print axioms Tails.contract_exp

end Dual

end
end Landau.Sharp
