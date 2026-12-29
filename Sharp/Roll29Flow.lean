module
public import Sharp.Roll29Generator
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
open Landau.Velocity.Atom

theorem backward_split (M : Space d) (f : Space d → ℝ) :
    Velocity.backward M f = fun x =>
      gen (-1) 0 f x + gen 0 M f x +
        (1/order d/2)*(∑ i, ∑ j, rot i j (rot i j f) x) := by
  funext x
  rw [Velocity.backward,laplace_weights]
  unfold Velocity.euler half
  simp [gen,heat,Matrix.one_apply]
  ring

theorem backward_eval (M : Space d) (U : Readout d) (hf : Poly n f) :
    U.eval (Velocity.backward M f) =
      U.eval (gen (-1) 0 f) + U.eval (gen 0 M f) +
        (1/order d/2)*(∑ i, ∑ j, U.eval (rot i j (rot i j f))) := by
  have hi (i) : Poly n (fun x => ∑ j, rot i j (rot i j f) x) :=
    Poly.sum (F:=fun j => rot i j (rot i j f)) _ (fun j _ => (hf.spin i j).spin i j)
  have hs := Poly.sum Finset.univ (fun i _ => hi i)
  rw [backward_split,U.add ((gen_poly _ _ hf).add (gen_poly _ _ hf)) (hs.smul _),
    U.add (gen_poly _ _ hf) (gen_poly _ _ hf),U.mul hs,
    lin_sum U _ (fun i _ => hi i)]
  refine congrArg (_ + ·) (congrArg (_ * ·) (Finset.sum_congr rfl fun i _ => ?_))
  exact lin_sum U _ (F:=fun j => rot i j (rot i j f)) fun j _ => (hf.spin i j).spin i j

theorem heat_perturb (U : Readout d) (z m p : Space d) (a : ℝ)
    (hz : ∀ i, z i = m i + a*p i) (hf : Poly n f) :
    U.eval (gen 0 z f) - U.eval (gen 0 m f) = a * U.eval (gen 0 p f) := by
  have he : gen 0 z f = fun x => gen 0 m f x + a*gen 0 p f x := by
    funext x
    simp only [gen,heat,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_add,hz,
      add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  rw [he,U.add (gen_poly _ _ hf) ((gen_poly _ _ hf).smul _),U.mul (gen_poly _ _ hf)]
  ring

#print axioms backward_eval
#print axioms heat_perturb

end Roll
end
end Landau.Sharp
