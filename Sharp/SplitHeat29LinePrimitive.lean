module
public import Sharp.SplitHeat29LinePrincipal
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

namespace SplitHeat

namespace BeamModel
open Turn Two Landau.Velocity.Walk
variable {i j k : Fin d} {T : ℝ} {G : Profile} {p : Space d}

def factor (d : ℕ) := beta d * Axial.n (order d) / 2

def allowance (d : ℕ) (T t : ℝ) :=
  (T/factor d)*Leading.area (beta d) (t/T)+t/3

def objective (d : ℕ) (T t : ℝ) :=
  factor d*expense (trialHeat T) d (hotWeight T) (coldWeight T) T t

theorem factor_pos (hd : 2 ≤ d) : 0 < factor d :=
  half_pos (mul_pos (j_pos hd) (n_pos hd))

theorem allowance' (hd : 2 ≤ d) (ht : 0 < T) (t : ℝ) :
    HasDerivAt (allowance d T)
      (Leading.major (beta d) (t/T)/factor d+1/3) t := by
  have hp := factor_pos hd
  apply ((((Leading.area_derivative (beta d) (t/T)).comp t
    ((hasDerivAt_id' t).div_const T)).const_mul (T/factor d)).add
    ((hasDerivAt_id' t).div_const 3)).congr_deriv
  field_simp

theorem allowance_cap (hd : 3 ≤ d) :
    ∀ᶠ T in 𝓝[>] (0:ℝ),
      principal d T (Orbit.clock.u T)+allowance d T T ≤ (d:ℝ)+1 := by
  have hd' : 2 ≤ d := by omega
  have hp := factor_pos hd'
  have hm := Leading.allowance (j_pos hd').le (j_le hd)
  rw [n_eq] at hm
  have hlt : Leading.area (beta d) 1 + factor d / 3 < Leading.budget (beta d) := by
    unfold factor at hp ⊢
    linarith only [hp,hm]
  filter_upwards [(reserve_limit hd').eventually (lt_mem_nhds hlt),self_mem_nhdsWithin]
    with T hh ht
  have ht' : 0 < T := ht
  change _ < reserve d T at hh
  have hr : reserve d T = factor d*((d:ℝ)+1-principal d T (Orbit.clock.u T))/T := by
    unfold reserve factor
    ring
  rw [hr,lt_div_iff₀ ht'] at hh
  rw [allowance,div_self ht'.ne']
  field_simp
  linarith only [hh]

#print axioms allowance'
#print axioms allowance_cap

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
