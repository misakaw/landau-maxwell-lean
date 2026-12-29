module
public import Sharp.SplitHeat29OrbitCurrent
public import Sharp.SplitHeat29OrbitScalar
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

namespace Orbit

variable (G : Profile) (A : Scheme d) (k : Fin d)

def N (t : ℝ) : Space d :=
  fun i => G.N A k t i - 2*spread k (A.M t) i

def billAt (t : ℝ) (z : Space d) :=
  bill A.L (A.M t) (N G A k t) (A.p t) (A.c t) (A.u t) z

def turnAt (t : ℝ) (I : Space d) :=
  fee k (A.p t) (A.c t) (G.diff t) I + G.charge A k t +
    scatter k (A.M t) (A.p t) I (A.u t)

def rate (t : ℝ) (f : Scalar d) (x : Space d) :=
  G.rate A k t f x + A.c t*coldAction k f x +
    4*A.u t*(mixed k (A.M t) f x + heat (spread k (A.M t)) f x)

theorem work_eq (t : ℝ) (f : Scalar d) (x : Space d) :
    work (A.M t) (N G A k t) (A.p t) (A.q t) (A.c t) (A.u t) f x =
      work (A.M t) (G.N A k t) (A.p t) (A.q t) (A.c t) (A.u t) f x +
        4*A.u t*heat (spread k (A.M t)) f x := by
  have he : heat (N G A k t) f x = heat (G.N A k t) f x -
      2*heat (spread k (A.M t)) f x := by
    simp only [N,heat,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  rw [work,work,he]
  ring

theorem corrected (hu : 0 < A.u t) (f : Scalar d) (x : Space d) :
    rate G A k t f x =
      work (A.M t) (N G A k t) (A.p t) (A.q t) (A.c t) (A.u t) f x +
      correction k (A.p t) (G.diff t) f x +
      A.c t*coldAction k f x + 4*A.u t*mixed k (A.M t) f x - G.charge A k t := by
  rw [rate,G.corrected A k hu,work_eq]
  ring

#print axioms corrected

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
