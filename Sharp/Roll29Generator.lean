module
public import Sharp.Roll29Plane
public import Sharp.Seed29Generator
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Roll
variable {d : ℕ}

open Flex (Mat)
open scoped Matrix
variable {A B Q : Mat d} {Y u z : Space d} {i j k : Fin d} {s t : ℝ}
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Angular
open Seed
open March (Readout)
variable {n : ℕ} {f : Space d → ℝ} {x : Space d}

theorem gen_zero (f : Space d → ℝ) : gen 0 0 f = 0 := by
  funext x
  simp [gen,heat]

theorem outer (u z : Space d) (f : Space d → ℝ) (x : Space d) :
    (∑ a, ∑ b, Matrix.vecMulVec u z a b*(x b*D a f x)) =
      (∑ a, u a*D a f x)*(∑ b, z b*x b) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [Matrix.vecMulVec_apply]; ring

theorem gen_blade (k : Fin d) (u : Space d) (f : Space d → ℝ) :
    gen (blade (e k) u) 0 f = Hot.twist k u f := by
  funext x
  simp only [gen,heat,blade,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib,
    Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero]
  rw [outer,outer]
  have he (p : Space d) : ∑ i, e k i*p i = p k := basis_dot _ _
  rw [he (fun i => D i f x),he x,Finset.mul_sum,Finset.sum_mul]
  unfold Hot.twist rot
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gen_pair (i k : Fin d) (f : Space d → ℝ) :
    gen (blade (e k) (e i)) 0 f = rot i k f := by
  rw [gen_blade]
  funext x
  exact basis_dot i (fun j => rot j k f x)

theorem rot_twist (k i : Fin d) (z : Space d) (hf : Poly n f) :
    rot i k (Hot.twist k z f) =
      fun x => ∑ b, z b*rot i k (rot b k f) x := by
  let p : Trial d n := ⟨f,hf⟩
  change rot i k (Hot.twist k z p.val) = _
  rw [← Hot.twirl_val,← opR_val,Hot.twirl,LinearMap.sum_apply,map_sum]
  funext x
  simp only [trial_sum,LinearMap.smul_apply,map_smul,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,opR_val]
  rfl

theorem gen_eval (k : Fin d) (U : Readout d) (u : Space d) (hf : Poly n f) :
    U.eval (gen (blade (e k) u) 0 f) =
      ∑ j, u j*U.eval (rot j k f) := by
  rw [gen_blade]
  exact lin_comb U u (F:=fun j => rot j k f) (fun j => hf.spin j k)

theorem gen_eval₂ (k : Fin d) (U : Readout d) (u : Space d) (hf : Poly n f) :
    U.eval (gen (blade (e k) u) 0 (gen (blade (e k) u) 0 f)) =
      ∑ i, u i * ∑ j, u j * U.eval (rot i k (rot j k f)) := by
  rw [gen_eval k U u (gen_poly _ _ hf),gen_blade]
  refine Finset.sum_congr rfl fun i _ => congrArg (u i * ·) ?_
  rw [rot_twist k i u hf]
  exact lin_comb U u (F:=fun j => rot i k (rot j k f)) (fun j => (hf.spin j k).spin i k)

#print axioms gen_pair
#print axioms gen_eval₂

end Roll
end
end Landau.Sharp
