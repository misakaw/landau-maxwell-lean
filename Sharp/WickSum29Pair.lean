module
public import Sharp.WickSum29Poly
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

def avg (U V : Readout d) (f p q : Space d → ℝ) :=
  U.eval (fun x => p x*shift V f q x)

theorem avg_const (U V : Readout d) (hp : Poly l p) (hq : Poly m q) (a : ℝ) :
    avg U V (fun _ => a) p q = U.eval p * (a*V.eval q) := by
  have he : shift V (fun _ => a) q = fun _ => a*V.eval q := funext fun _ => V.mul hq a
  rw [avg,he]
  simpa only [mul_comm (a*V.eval q)] using U.mul hp (a*V.eval q)

theorem avg_add (U V : Readout d) (hf : Poly n f) (hg : Poly n g)
    (hp : Poly l p) (hq : Poly m q) :
    avg U V (fun y => f y+g y) p q = avg U V f p q + avg U V g p q := by
  simp only [avg,shift_add V hf hg hq,mul_add]
  exact U.add (hp.mul (shift_poly V hf hq)) (hp.mul (shift_poly V hg hq))

theorem avg_smul (U V : Readout d) (hf : Poly n f) (hp : Poly l p)
    (hq : Poly m q) (a : ℝ) :
    avg U V (fun y => a*f y) p q = a*avg U V f p q := by
  simp only [avg,shift_smul V hf hq,mul_left_comm (p _) a]
  exact U.mul (hp.mul (shift_poly V hf hq)) a

theorem avg_coord (U V : Readout d) (hf : Poly n f) (hp : Poly l p) (hq : Poly m q)
    (i : Fin d) :
    avg U V (fun y => y i*f y) p q =
      avg U V f (fun x => x i*p x) q + avg U V f p (fun y => y i*q y) := by
  have he : (fun x => p x*shift V (fun y => y i*f y) q x) =
      fun x => x i*p x*shift V f q x + p x*shift V f (fun y => y i*q y) x := by
    funext x
    rw [shift_coord V hf hq]
    ring
  rw [avg,he,lin_add U ((Poly.coord i hp).mul (shift_poly V hf hq))
    (hp.mul (shift_poly V hf (Poly.coord i hq)))]
  rfl

theorem exchange (U V : Readout d) (hf : Poly n f) (hp : Poly l p) (hq : Poly m q) :
    avg U V f p q = avg V U f q p := by
  induction hf generalizing l m p q with
  | const n a => rw [avg_const U V hp hq,avg_const V U hq hp];ring
  | add hf hg hi hj => rw [avg_add U V hf hg hp hq,avg_add V U hf hg hq hp,hi hp hq,hj hp hq]
  | smul a hf hi => rw [avg_smul U V hf hp hq,avg_smul V U hf hq hp,hi hp hq]
  | step _ hi => exact hi hp hq
  | coord i hf hi =>
    rw [avg_coord U V hf hp hq,avg_coord V U hf hq hp,
      hi (Poly.coord i hp) hq,hi hp (Poly.coord i hq),add_comm]

#print axioms exchange

end WickSum
end
end Landau.Sharp
