module
public import Sharp.Seed29Contract
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Seed
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix
variable {n m : ℕ} {f g : Space d → ℝ} {U : Readout d}
    {A B Q : Mat d} {Y a : Space d} {i j k : Fin d}

theorem Wick.gen_derivative (h : Wick U Y Q) (A : Mat d) (a : Space d)
    (hf : Poly n f) (i : Fin d) :
    U.eval (gen A a (fun x => x i*f x)) =
      flowY A Y i * U.eval f + Y i * U.eval (gen A a f) +
      ∑ j, (flowQ A a Q i j * U.eval (D j f) + Q i j * U.eval (gen A a (D j f))) := by
  have hp : Poly (n+1) (fun x => ∑ j, A i j*(x j*f x)) :=
    Poly.sum (F:=fun j x => A i j*(x j*f x)) _ fun j _ => (hf.coord j).smul _
  have hq := (gen_poly A a hf).coord i
  have he (j) : U.eval (D j (gen A a f)) =
      U.eval (gen A a (D j f)) + ∑ k, A k j * U.eval (D k f) := by
    have hr : Poly n (fun x => ∑ k, A k j * D k f x) :=
      Poly.sum (F:=fun k x => A k j*D k f x) _ fun k _ => (hf.dx k).smul _
    rw [D_gen A a hf,U.add (gen_poly A a (hf.dx j)) hr,
      lin_comb U (fun k => A k j) (F := fun k => D k f) (fun k => hf.dx k)]
  rw [gen_coord A a hf,lin_add U (hp.add hq) ((hf.dx i).smul (2*a i)),
    U.add hp hq,U.mul (hf.dx i),h.coord (gen_poly A a hf),
    lin_comb U (A i) (F := fun j x => x j*f x) (fun j => hf.coord j)]
  simp only [h.coord hf,he]
  exact contract A a Q Y i (fun j => U.eval (D j f))
    (fun j => U.eval (gen A a (D j f))) (U.eval f) (U.eval (gen A a f))

#print axioms Wick.gen_derivative

end Seed
end
end Landau.Sharp
