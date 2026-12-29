module
public import Sharp.Seed29Wick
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

def gen (A : Mat d) (a : Space d) (f : Space d → ℝ) (x : Space d) :=
  (∑ i, ∑ j, A i j*(x j * D i f x)) + heat a f x

theorem gen_poly (A : Mat d) (a : Space d) (hf : Poly n f) :
    Poly n (gen A a f) :=
  (Poly.sum (F:=fun i x => ∑ j, A i j*(x j*D i f x)) _ fun i _ =>
    Poly.sum (F:=fun j x => A i j*(x j*D i f x)) _ fun j _ =>
      ((hf.deriv_coord i).2 j).smul _).add
    (Poly.sum (F:=fun i x => a i*D i (D i f) x) _ fun i _ => ((hf.dx i).dx i).smul _)

theorem D_lift (hf : Poly n f) (i j : Fin d) :
    D j (fun x => x i*f x) =
      fun x => (if j=i then (1:ℝ) else 0)*f x+x i*D j f x :=
  funext fun x => by rw [D_mul j x (f:=fun v => v i) (by fun_prop) hf.smooth,D_coord]

theorem D_gen (A : Mat d) (a : Space d) (hf : Poly n f) (j : Fin d) :
    D j (gen A a f) = fun x => gen A a (D j f) x + ∑ k, A k j*D k f x := by
  have hs := hf.smooth
  have hd (k l : Fin d) (x) :
      D j (fun v => A k l*(v l*D k f v)) x =
        A k l*(x l*D k (D j f) x) + (if j=l then A k l*D k f x else 0) := by
    rw [D_mul j x (f:=fun _ => A k l) contDiff_const (by fun_prop),D_const,zero_mul,zero_add,
      D_lift (hf.dx k),show D j (D k f) = D k (D j f) from funext fun y => D_comm j k y hs]
    by_cases he : j=l <;> simp [he]
    ring
  funext x
  have ht : ContDiff ℝ ∞ (heat a f) := by unfold heat; fun_prop
  unfold gen
  rw [D_add j x (by fun_prop) ht,heat_dx a hs,
    D_sum j x _ (fun k x => ∑ l, A k l*(x l * D k f x)) (by intros; fun_prop)]
  have he (k : Fin d) := D_sum j x Finset.univ (fun l x => A k l*(x l*D k f x))
    (by intros; fun_prop)
  simp only [he,hd,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  ring

theorem gen_coord (A : Mat d) (a : Space d) (hf : Poly n f) (i : Fin d) :
    gen A a (fun x => x i*f x) = fun x =>
      (∑ j, A i j*(x j*f x))+x i*gen A a f x+2*a i*D i f x := by
  have hs := hf.smooth
  have he (j : Fin d) (x) :
      D j (D j (fun x => x i*f x)) x =
        (if j=i then 2*D j f x else 0) + x i*D j (D j f) x := by
    rw [D_lift hf,D_add j x (by fun_prop) (by fun_prop),
      D_mul j x (f:=fun _ => if j=i then (1:ℝ) else 0) contDiff_const hs,
      D_const,D_lift (hf.dx j)]
    by_cases h : j=i <;> simp [h]
    ring
  funext x
  have hp (j l : Fin d) :
      A j l*(x l*D j (fun v => v i*f v) x) =
        (if j=i then A j l*(x l*f x) else 0) + x i*(A j l*(x l*D j f x)) := by
    rw [D_lift hf]
    by_cases h : j=i <;> simp [h] <;> ring
  have hq (j : Fin d) :
      a j*D j (D j (fun v => v i*f v)) x =
        (if j=i then 2*a j*D j f x else 0) + x i*(a j*D j (D j f) x) := by
    rw [he]
    by_cases h : j=i <;> simp [h] <;> ring
  have hu (j : Fin d) :
      (∑ l, if j=i then A j l*(x l*f x) else 0) =
        if j=i then ∑ l, A j l*(x l*f x) else 0 := by
    by_cases h : j=i <;> simp [h]
  simp only [gen,heat,hp,hq,Finset.sum_add_distrib,hu,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,← Finset.mul_sum]
  ring

#print axioms D_gen
#print axioms gen_coord

end Seed
end
end Landau.Sharp
