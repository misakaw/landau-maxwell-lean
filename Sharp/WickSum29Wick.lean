module
public import Sharp.WickSum29Pair
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace WickSum
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout)
open Flex (Mat)
open scoped Matrix BigOperators
variable {n m : ℕ} {p q : Space d → ℝ} {U : Readout d}
    {x y : Space d} {k i j : Fin d}
open Seed (Wick lin_add)
variable {f g : Space d → ℝ} {l : ℕ} {V : Readout d} {A B : Mat d}

def combine (U V : Readout d) : Readout d where
  eval f := avg U V f (fun _ => 1) (fun _ => 1)
  add := by
    intro n f g hf hg
    exact avg_add U V hf hg (Poly.const 0 1) (Poly.const 0 1)
  mul := by
    intro n f hf c
    exact avg_smul U V hf (Poly.const 0 1) (Poly.const 0 1) c

theorem combine_eq (U V : Readout d) (f : Space d → ℝ) :
    (combine U V).eval f = U.eval (fun x => V.eval (fun y => f (x+y))) := by
  simp only [combine,avg,shift,one_mul,mul_one]

theorem combine_comm (U V : Readout d) (hf : Poly n f) :
    (combine U V).eval f = (combine V U).eval f :=
  exchange U V hf (Poly.const 0 1) (Poly.const 0 1)

theorem inner (U : Readout d) (hv : Wick V y B) (hf : Poly n f) (i : Fin d) :
    avg U V f (fun _ => 1) (fun x => x i*1) =
      y i*(combine U V).eval f + ∑ j, B i j*(combine U V).eval (D j f) := by
  have he : shift V f (fun x => x i*1) =
      fun t => y i*shift V f (fun _ => 1) t +
        ∑ j, B i j*shift V (D j f) (fun _ => 1) t := by
    funext t
    have hh := hv.coord (translate hf t) i
    simp only [derive hf] at hh
    simp only [shift,mul_one]
    rw [show (fun s => f (t+s)*s i) = fun s => s i*f (t+s) by funext s;ring]
    exact hh
  have hg (j : Fin d) := shift_poly V (hf.dx j) (Poly.const 0 1)
  have hf' := shift_poly V hf (Poly.const 0 1)
  simp only [combine,avg,one_mul,he]
  rw [lin_add U (hf'.smul _) (Poly.sum _ (F:=fun j t => B i j*shift V (D j f)
      (fun _ => 1) t) (fun j _ => (hg j).smul _)),U.mul hf',
    Seed.lin_comb U (B i) hg]

theorem wick (hu : Wick U x A) (hv : Wick V y B) :
    Wick (combine U V) (x+y) (A+B) := by
  refine ⟨fun c => ?_,?_⟩
  · rw [combine_eq]
    simp only [hu.const,hv.const]
  intro n f hf i
  change avg U V (fun y => y i*f y) (fun _ => 1) (fun _ => 1) = _
  rw [avg_coord U V hf (Poly.const 0 1) (Poly.const 0 1),
    exchange U V hf (Poly.coord i (Poly.const 0 1)) (Poly.const 0 1),
    inner V hu hf,inner U hv hf,combine_comm V U hf]
  simp only [fun j => combine_comm V U (hf.dx j),Pi.add_apply,Matrix.add_apply,
    add_mul,Finset.sum_add_distrib]
  ring

#print axioms wick

end WickSum
end
end Landau.Sharp
