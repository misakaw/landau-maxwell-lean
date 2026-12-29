module
public import Sharp.SplitHeat29Retain
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

variable {M p : Space d} {c u v : ℝ}

def current (k i : Fin d) (p : Space d) (c : ℝ) (f : Scalar d) (x : Space d) :=
  rot i k (D k f) x - p k*((1/p i)*D i f x + (c/2)*x i)

theorem current_poly (k i : Fin d) (p : Space d) (c : ℝ) (hf : Poly n f) :
    Poly (n+1) (current k i p c f) :=
  (((hf.dx k).spin i k).step).sub
    (((((hf.dx i).step).smul _).add (((Poly.variable i).mono (by omega)).smul _)).smul _)

theorem axialBox_eq (hi : i ≠ k) (p : Space d) (c : ℝ) (f : Scalar d) (x : Space d) :
    axialBox k p c f x i = (1/p k)*(current k i p c f x)^2 := by
  rw [axialBox,ite_eq_right hi,current]
  ring

theorem axialBox_poly (k i : Fin d) (p : Space d) (c : ℝ) (hf : Poly n f) :
    Poly ((n+1)*2) (fun x => axialBox k p c f x i) := by
  by_cases hi : i=k
  · simp only [axialBox,ite_eq_left hi]
    exact Poly.const _ _
  simp_rw [axialBox_eq hi]
  exact ((current_poly k i p c hf).pow 2).smul _

theorem current_divergence (k i : Fin d) (p : Space d) (c : ℝ)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    D i (current k i p c f) x = D i (rot i k (D k f)) x -
      p k*((1/p i)*D i (D i f) x + c/2) := by
  unfold current
  simp (disch := fun_prop) only [D_sub,D_add,D_mul,D_const,D_coord,zero_mul,
    zero_add,ite_true,mul_one]

#print axioms axialBox_poly
#print axioms current_divergence

end SplitHeat
end Dual
end
end Landau.Sharp
