module
public import Sharp.SplitHeat29LinePure
public import Sharp.SplitHeat29LineDesign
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

theorem top_trial (hd : 2 ≤ d) (T : ℝ) :
    ∃ u, Tendsto (fun t => Line.top d t (Orbit.clock.u t) ((trialHeat T).axial t))
      (𝓝[>] (0:ℝ)) (𝓝 u) := by
  have hn := n_pos hd
  have hs : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hh := ((X_first.mul (H_scale hd)).add ((hs.const_mul 5).const_sub (11*T))).div
    (cap_scale hd) (by positivity)
  refine ⟨_,hh.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  change (Orbit.clock.u t/t * (H d t/t) + (11*T-5*t))/(Line.cap d t/t^2) =
    (Orbit.clock.u t*H d t + t^2*(11*T-5*t))/Line.cap d t
  rw [div_mul_div_comm,← sq]
  have h₁ : 11*T-5*t = t^2*(11*T-5*t)/t^2 := by field_simp
  conv_lhs => rw [h₁,← add_div,div_div_div_cancel_right₀ (by positivity)]

theorem low_trial (hd : 2 ≤ d) (T : ℝ) :
    ∃ v, Tendsto (fun t => Line.low d t (Orbit.clock.u t) ((trialHeat T).H t))
      (𝓝[>] (0:ℝ)) (𝓝 v) := by
  have hn := n_pos hd
  have hg := (g' hd 0).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hb := Chord.first_limit (f:=(trialHeat T).H) (by simp [trialHeat]) (heat_side T 0)
  refine ⟨_,(((X_first.mul hg).add hb).div (E_scale hd) (by positivity)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  change (Orbit.clock.u t/t*g d t+(trialHeat T).H t/t)/(E d t/t) =
    (Orbit.clock.u t*g d t+(trialHeat T).H t)/E d t
  rw [div_mul_eq_mul_div,← add_div,div_div_div_cancel_right₀ ht'.ne']

def reserve (d : ℕ) (s : ℝ) :=
  beta d * Axial.n (order d) * ((d:ℝ)+1-principal d s (Orbit.clock.u s))/(2*s)

theorem reserve_limit (hd : 2 ≤ d) :
    Tendsto (reserve d) (𝓝[>] (0:ℝ)) (𝓝 (Leading.budget (beta d))) := by
  have hh := ((top_first hd).add ((low_first hd).const_mul (order d))).const_mul
    (-(beta d*Axial.n (order d)))
  have he : -(beta d*Axial.n (order d))*(1-2*(Axial.n (order d)+1)/3+
      order d*(1/2-Axial.n (order d))) = Leading.budget (beta d) := by
    have hq := order_pos hd
    unfold Leading.budget
    rw [n_eq]
    unfold beta Axial.n
    field_simp
    ring
  rw [he] at hh
  refine hh.congr' (Eventually.of_forall fun s => ?_)
  simp only [reserve,principal]
  have h : (d:ℝ)+1 = order d+2 := by unfold order;ring
  rw [h]
  ring

#print axioms reserve_limit

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
