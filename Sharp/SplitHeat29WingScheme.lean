module
public import Sharp.SplitHeat29WingTerms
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

namespace Wing
open Turn Two Landau.Velocity.Walk BeamModel
open Landau.Sharp.Digits.Vector.CoreWing
open Rectangle
variable {t T δ a g : ℝ} {p : Tray}
variable {i k : Fin d}

def profile (d : ℕ) (T δ : ℝ) : Profile where
  H := (shift T).H
  D := (shift T).D
  κ := 0
  axial t := (shift T).axial t+(4*δ+(1+beta d)*scale t)/3*Orbit.clock.u t
  speed t := (shift T).speed t+(4*δ+(1+beta d)*scale t)/3*Orbit.clock.c t+(1+beta d)*scale t/3

def weightsAt (k : Fin d) (T δ : ℝ) := Dual.axis k (high d T δ) (wc T)
def scheme (μ : Measure (Space d)) (k : Fin d) (T δ : ℝ) :=
  Orbit.clock.scheme μ k (weightsAt k T δ) T

theorem valid (μ : Measure (Space d)) (k : Fin d) (T δ : ℝ) :
    (profile d T δ).Valid (scheme μ k T δ) T := by
  have h₀ : Orbit.clock.u 0 = 0 := by simp [clk,scale]
  refine ⟨⟨by simp [profile,shift,scale],fun t _ => shift_diag T t,
    (Orbit.clock_valid T).positive⟩,by simp [profile,shift,h₀,scale],?_⟩
  intro t _
  apply ((shift_speed T t).add (((((Chord.scale_ode t).const_mul (1+beta d)).const_add
    (4*δ)).div_const 3).mul (X' t))).congr_deriv
  have hu : 2*(1-scale t)*Orbit.clock.u t = scale t := by
    rw [clk]
    have := remaining t
    field_simp
  dsimp [profile]
  linear_combination (1+beta d)/3*hu

theorem positive_weight (ht : 0 < T) (hδ : 0 ≤ δ) (k i : Fin d) :
    0 < weightsAt k T δ i := by
  have := positive ht
  have := remaining T
  have hb : 0 ≤ beta d := by
    have hd : 1 ≤ d := by have := k.isLt;omega
    unfold beta order
    exact one_div_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hd))
  unfold weightsAt Dual.axis high wc ratio
  split <;> positivity

theorem match_weight (ht : 0 < T) (k i : Fin d) (δ : ℝ) :
    1/weightsAt k T δ i = 2*(profile d T δ).shift k T i := by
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
  change evolve (Dual.axis k (high d T δ) (wc T)) T t = _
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

end Wing

end SplitHeat
end Dual
end
end Landau.Sharp
