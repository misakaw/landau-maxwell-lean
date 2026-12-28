module
public import Sharp.Arc28Matrix
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Arc

open Landau.Dynamics Landau.Velocity.Atom

variable {p q x y l u v z c : ℝ}


variable {P : Sym}

def Sym.pair (P : Sym) (x y u v : ℝ) := P.a*x*u + P.b*(x*v+y*u)+P.c*y*v
def Sym.tracePair (P B : Sym) := P.a*B.a+2*P.b*B.b+P.c*B.c
def Sym.variation (P B : Sym) := (P.adj.tracePair B)^2/2-P.det*B.det

theorem Sym.adj_nonneg (ha : 0 < P.a) (hd : 0 ≤ P.det) (x y : ℝ) :
    0 ≤ P.adj.form x y := by
  apply nonneg_of_mul_nonneg_right _ ha
  have he : P.a*P.adj.form x y = (P.a*y-P.b*x)^2+P.det*x^2 := by
    simp only [adj,form,det]
    ring
  rw [he]
  positivity

theorem Sym.variation_nonneg (ha : 0 < P.a) (hd : 0 ≤ P.det) (B : Sym) :
    0 ≤ P.variation B := by
  have he : P.a^2*P.variation B =
      (P.det*B.a)^2/2 + (P.a^2*B.c-2*P.a*P.b*B.b+P.b^2*B.a)^2/2 +
      P.det*(P.a*B.b-P.b*B.a)^2 := by
    simp only [variation,adj,tracePair,det]
    ring
  apply nonneg_of_mul_nonneg_right _ (pow_pos ha 2)
  rw [he]
  positivity

theorem Sym.expand (P : Sym) (r t x y u v : ℝ) :
    P.form (r*x+t*u) (r*y+t*v) =
      P.form x y*r^2+2*P.pair x y u v*(r*t)+P.form u v*t^2 := by
  unfold form pair
  ring

#print axioms Sym.variation_nonneg

end Arc

end
end Landau.Sharp
