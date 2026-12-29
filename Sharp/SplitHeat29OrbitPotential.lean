module
public import Sharp.SplitHeat29OrbitPhysical
public import Sharp.Beam28Rich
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

open Landau.Velocity.Walk

def clock : Delta.Clock where
  u t := (Real.exp (2*t)-1)/2
  c t := Real.exp (2*t)

theorem clock_valid (T : ℝ) : clock.Valid T where
  initial := by simp [clock]
  positive t ht := half_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith [ht.1])))
  derivative t _ := by
    have h := ((((hasDerivAt_id' t).const_mul 2).exp).sub_const 1).div_const 2
    change HasDerivAt (fun x => (Real.exp (2*x)-1)/2) (Real.exp (2*t)) t
    exact h.congr_deriv (by ring)
  cont := by simp only [clock];fun_prop

theorem scaled (ν : Curve d) (t : ℝ) :
    2*clock.u t*dissipationAt ν t = ScaledD ν t := by
  unfold ScaledD
  simp only [clock]
  ring

/-- Sum of the completed-square terms, evaluated also at zero. -/
def potential (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (k : Fin d) (t : ℝ) :=
  ∑ i, A.p t i * floor μ k t (A.u t) (G.shift k t i) G.κ i

theorem potential_zero (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (k : Fin d)
    (h : A.u 0 = 0) :
    potential G A μ k 0 = G.toGauge.start (A.p 0) μ k := by
  unfold potential Delta.Gauge.start
  apply Finset.sum_congr rfl
  intro i _
  have hv : clockVar μ 0 i = 0 := by
    simp [clockVar,clockTemp,thermalFactor]
  rw [floor,hv,h,β]
  simp only [Ray.side,meanSq,mul_zero,zero_mul,zero_add,add_zero,Real.exp_zero,
    one_pow,one_mul]
  split <;> ring

def principal (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (k : Fin d) (t : ℝ) :=
  ∑ i, 2*α μ k t (A.u t) 0 G.κ i

theorem price_sub (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (k : Fin d) (t : ℝ) :
    (∑ i, (2*α μ k t (A.u t) 0 G.κ i -
      A.p t i*floor μ k t (A.u t) (G.shift k t i) G.κ i)) =
      principal G A μ k t - potential G A μ k t := Finset.sum_sub_distrib _ _

#print axioms clock_valid
#print axioms scaled
#print axioms potential_zero

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
