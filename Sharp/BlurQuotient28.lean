module
public import Sharp.BlurData28
public import Sharp.BlurJet28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Blur

open Landau.Dynamics Landau.Velocity.Atom

variable {x y z : Space d} {α β q δ : ℝ}


variable [NeZero d] {E : Experiment d} {ρ : Measure (Space d)}
    {V : World d → Space d} {i : Fin d}


def quotient (E : Experiment d) (ρ : Measure (Space d)) (a t h : ℝ)
    (p : World d) : Space d := h⁻¹ • (position E ρ a (t+h) p-position E ρ a t p)

def VelocityLimit (E : Experiment d) (ρ μ : Measure (Space d)) (a t : ℝ)
    (V : World d → Space d) : Prop :=
  (∀ i, MemLp (fun p => V p i) 2 (E.P.prod μ)) ∧
    ∀ i, Tendsto (fun h => ∫ p, (quotient E ρ a t h p i - V p i)^2 ∂E.P.prod μ)
      (𝓝[≠] (0:ℝ)) (𝓝 0)

variable (H : Interpolation ρ μ a δ)
include H


def Interpolation.speed (H : Interpolation ρ μ a δ) (t : ℝ) (i : Fin d) :=
  (1-δ)*clockCoordSpeed H.dim H.ref i t + δ*(Real.exp (-2*t)*(1+1/(2*t)))

theorem Interpolation.quot_mem (E : Experiment d) (ht : 0 < t) (hh : 0 < t+h) (i : Fin d) :
    MemLp (fun p => quotient E ρ a t h p i) 2 (E.P.prod μ) :=
  ((H.mem E hh i).sub (H.mem E ht i)).const_mul h⁻¹

theorem Interpolation.quot_pair (E : Experiment d) (ht : 0 < t)
    {k : ℝ} (hh : 0 < t+h) (hk : 0 < t+k) (i : Fin d) :
    Mean (E.P.prod μ) (clockRect (mixed ρ δ i) t h k)
      (fun p => quotient E ρ a t h p i * quotient E ρ a t k p i) := by
  have ha := ((H.cov E hh hk i).sub (H.cov E hh ht i)).sub
    ((H.cov E ht hk i).sub (H.cov E ht ht i))
  refine (ha.div (h*k)).congr ?_
  intro p
  simp only [quotient,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
  ring

theorem Interpolation.quot_limit (E : Experiment d) (ht : 0 < t) (i : Fin d) :
    Tendsto (fun z : ℝ × ℝ => ∫ p, quotient E ρ a t z.1 p i * quotient E ρ a t z.2 p i
        ∂E.P.prod μ) clockFilter (𝓝 (H.speed t i)) := by
  have hl := ((clock_coordinate_mixed H.dim H.ref i ht).const_mul (1-δ)).add
    ((kernel_mixed ht).const_mul δ)
  refine hl.congr' ?_
  have he := clock_event ht zero_lt_one
  unfold clockFilter
  filter_upwards [he.prod_mk he] with z hz
  rw [(H.quot_pair E ht hz.1.2.1 hz.2.2.1 i).value]
  unfold clockRect mixed
  ring

theorem Interpolation.derivative (E : Experiment d) (ht : 0 < t) :
    ∃ V, VelocityLimit E ρ μ a t V := by
  have h := (clock_event ht zero_lt_one).mono fun _ h => H.quot_mem E ht h.2.1
  have hl := tendsto_finsetSum Finset.univ (fun i _ => H.quot_limit E ht i)
  have hc : Tendsto (fun z : ℝ × ℝ =>
      ∫ p, clockDot (quotient E ρ a t z.1 p) (quotient E ρ a t z.2 p) ∂E.P.prod μ)
      clockFilter (𝓝 (∑ i, H.speed t i)) := by
    refine hl.congr' ?_
    unfold clockFilter
    filter_upwards [h.prod_mk h] with z hz
    unfold clockDot
    exact (integral_finsetSum Finset.univ (fun i _ =>
      (hz.1 i).integrable_mul (hz.2 i))).symm
  obtain ⟨V,hm,hn,_⟩ := clock_vector_limit (W := quotient E ρ a t) h hc
  exact ⟨V,hm,hn⟩

#print axioms Interpolation.derivative

end Blur

end
end Landau.Sharp
