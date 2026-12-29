module
public import Sharp.SplitHeat29BandExpense
public import Sharp.SplitHeat29TangentRequest
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)}

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat

namespace Band
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreBand
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

def profile (T δ : ℝ) : Profile where
  H := (shift T).H
  D := (shift T).D
  κ := 0
  axial t := (shift T).axial t+δ*Orbit.clock.u t
  speed t := (shift T).speed t+δ*Orbit.clock.c t

def weightsAt (k : Fin d) (T δ : ℝ) := Dual.axis k (high T δ) (wc T)
def scheme (μ : Measure (Space d)) (k : Fin d) (T δ : ℝ) :=
  Orbit.clock.scheme μ k (weightsAt k T δ) T

theorem valid (μ : Measure (Space d)) (k : Fin d) (T δ : ℝ) :
    (profile T δ).Valid (scheme μ k T δ) T := by
  have h₀ : Orbit.clock.u 0 = 0 := by simp [clk,scale]
  refine ⟨⟨by simp [profile,shift,scale],fun t _ => shift_diag T t,
    (Orbit.clock_valid T).positive⟩,by simp [profile,shift,h₀,scale],?_⟩
  intro t _
  exact (shift_speed T t).add ((X' t).const_mul δ)

theorem positive_weight (ht : 0 < T) (hδ : 0 ≤ δ) (k i : Fin d) :
    0 < weightsAt k T δ i := by
  have := positive ht
  have := remaining T
  unfold weightsAt Dual.axis high wc ratio
  split <;> positivity

theorem match_weight (ht : 0 < T) (k i : Fin d) (δ : ℝ) :
    1/weightsAt k T δ i = 2*(profile T δ).shift k T i := by
  have h := remaining T
  have hy := positive ht
  by_cases hi : i=k
  · simp only [weightsAt,Dual.axis,hi,ite_true,profile,Profile.shift,two,high,one_div,inv_div]
    rw [shift,clk,ratio]
    dsimp
    field_simp
    ring
  simp only [weightsAt,Dual.axis,ite_eq_right hi,Profile.shift,profile,two]
  exact (matches_eq T).2

namespace Feed
variable (v : Feed d δ T t p g a)
include v

theorem clock_X : Orbit.clock.u t = p.X := v.clock_u
theorem clock_C : Orbit.clock.c t = p.c := v.clock_c

theorem pricing (μ : Measure (Space d)) (k : Fin d) :
    (scheme μ k T δ).p t = Dual.axis k (p.rr a) (p.ll a) := by
  change evolve (Dual.axis k (high T δ) (wc T)) T t = _
  rw [BeamModel.weights,v.prices.1,v.prices.2]
  rfl

theorem n_eq : Axial.n (order d) = p.n := by
  unfold Axial.n
  rw [v.q,one_div_one_div]
  rfl

theorem forcing (μ : Measure (Space d)) (k : Fin d) :
    (scheme μ k T δ).q t = Dual.axis k (p.hotQ a) (p.coldQ a) := by
  rw [Scheme.q,v.pricing]
  change force (star k) _ (Orbit.clock.c t) = _
  rw [source_pair v.two,show 1/order d = p.j from v.rank,v.clock_C]
  rfl

end Feed

end Band

end SplitHeat
end Dual
end
end Landau.Sharp
