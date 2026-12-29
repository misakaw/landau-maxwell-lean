module
public import Sharp.SplitHeat29Adjust
public import Sharp.Aniso29MovingHeat
public import Sharp.Drift28Gauge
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

def two (k : Fin d) (v w : ℝ) : Space d := fun i => if i=k then v else w

theorem heat_two (k : Fin d) (v w : ℝ) (f : Scalar d) (x : Space d) :
    heat (two k v w) f x = v*Delta.hess k k f x +
      w*(∑ i ∈ Finset.univ.erase k, Delta.hess i i f x) := by
  rw [heat,← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),Finset.mul_sum]
  simp only [two,ite_true,Delta.hess]
  exact congrArg (_+·) (Finset.sum_congr rfl fun i hi => by rw [ite_eq_right
    (Finset.mem_erase.mp hi).1])

theorem heat_trace (k : Fin d) (v w : ℝ) (f : Scalar d) (x : Space d) :
    heat (two k v w) f x = w*Delta.lap f x + (v-w)*Delta.hess k k f x := by
  rw [heat_two,Delta.lap,← Finset.add_sum_erase Finset.univ (fun i => D i (D i f) x)
    (Finset.mem_univ k)]
  unfold Delta.hess
  ring

/-- The transverse coefficient is carried by the scalar gauge,
including its initial-label multiplier. -/
structure Profile extends Delta.Gauge where
  axial : ℝ → ℝ
  speed : ℝ → ℝ

namespace Profile
variable (G : Profile) (A : Scheme d) (k : Fin d) {T : ℝ} {F : ℝ → Scalar d}

structure Valid (T : ℝ) : Prop extends G.toGauge.Valid A T where
  origin : G.axial 0 = 0
  axis : ∀ t ∈ Icc 0 T, HasDerivAt G.axial (G.speed t) t

def diff (t : ℝ) := G.axial t-G.H t
def shift (t : ℝ) := two k (G.axial t) (G.H t)
def demand (t : ℝ) := two k (G.speed t+2*G.H t)
  (G.D t+2*G.H t+2*(1/order d)*(G.H t-G.axial t))

def charge (t : ℝ) :=
  2*(G.H t*(∑ i, A.q t i)+G.diff t*A.q t k)

def energy (t : ℝ) (f : Scalar d) (x : Space d) :=
  A.energy t f x - 2*(G.H t*Delta.lap f x + G.diff t*Delta.hess k k f x)

def rate (t : ℝ) (f : Scalar d) (x : Space d) :=
  work (A.M t) (A.N t) (A.p t) (A.q t) (A.c t) (A.u t) f x -
    2*heat (G.demand k t) f x + 8*(1/order d)*G.diff t*Delta.rotDiv k f x -
    G.charge A k t

def N (t : ℝ) :=
  adjusted (A.N t) (A.u t) (G.demand k t + flux k (A.p t) (G.diff t))

theorem corrected {t : ℝ} (hu : 0 < A.u t) (f : Scalar d) (x : Space d) :
    G.rate A k t f x =
      work (A.M t) (G.N A k t) (A.p t) (A.q t) (A.c t) (A.u t) f x +
      correction k (A.p t) (G.diff t) f x - G.charge A k t := by
  rw [N,work_adjust _ _ _ _ _ hu.ne',heat_add,correction,rate]
  ring

#print axioms corrected
end Profile

end SplitHeat
end Dual
end
end Landau.Sharp
