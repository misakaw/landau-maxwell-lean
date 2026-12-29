module
public import Sharp.Moment29Image
public import Sharp.Seed29Wick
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

theorem translate (hf : Poly n f) (x : Space d) :
    Poly n (fun y => f (x+y)) := by
  simpa only [Moment.affine,Matrix.one_mulVec] using
    Moment.poly_affine x (1 : Mat d) hf

theorem derive (hf : Poly n f) (x : Space d) (i : Fin d) :
    D i (fun y => f (x+y)) = fun y => D i f (x+y) := by
  simpa [Moment.affine,Matrix.one_apply] using Moment.affine_D x (1 : Mat d) hf i

def shift (V : Readout d) (f q : Space d → ℝ) (x : Space d) :=
  V.eval (fun y => f (x+y)*q y)

theorem shift_add (V : Readout d) (hf : Poly n f) (hg : Poly n g) (hq : Poly m q) :
    shift V (fun y => f y+g y) q = fun x => shift V f q x + shift V g q x := by
  funext x
  simp only [shift,add_mul]
  exact V.add ((translate hf x).mul hq) ((translate hg x).mul hq)

theorem shift_smul (V : Readout d) (hf : Poly n f) (hq : Poly m q) (a : ℝ) :
    shift V (fun y => a*f y) q = fun x => a*shift V f q x := by
  funext x
  simp only [shift,mul_assoc]
  exact V.mul ((translate hf x).mul hq) a

theorem shift_coord (V : Readout d) (hf : Poly n f) (hq : Poly m q) (i : Fin d) :
    shift V (fun y => y i*f y) q =
      fun x => x i*shift V f q x + shift V f (fun y => y i*q y) x := by
  funext x
  have he : (fun y => (x+y) i*f (x+y)*q y) =
      fun y => x i*(f (x+y)*q y) + f (x+y)*(y i*q y) :=
    funext fun y => by rw [Pi.add_apply];ring
  rw [shift,he,lin_add V (((translate hf x).mul hq).smul _)
    ((translate hf x).mul (Poly.coord i hq)),V.mul ((translate hf x).mul hq)]
  rfl

theorem shift_poly (V : Readout d) (hf : Poly n f) (hq : Poly m q) :
    Poly n (shift V f q) := by
  induction hf generalizing m q with
  | const n a => exact Poly.const n (V.eval (fun y => a*q y))
  | add hf hg hi hj => rw [shift_add V hf hg hq];exact (hi hq).add (hj hq)
  | smul a hf hi => rw [shift_smul V hf hq];exact (hi hq).smul a
  | step _ hi => exact (hi hq).step
  | coord i hf hi =>
    rw [shift_coord V hf hq]
    exact (Poly.coord i (hi hq)).add (hi (Poly.coord i hq)).step

#print axioms shift_poly
#print axioms derive

end WickSum
end
end Landau.Sharp
