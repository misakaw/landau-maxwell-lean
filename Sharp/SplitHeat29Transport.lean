module
public import Sharp.SplitHeat29Profile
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

namespace Profile
variable {G : Profile} {A : Scheme d} {T : ℝ} {F : ℝ → Scalar d}

theorem Valid.transport (h : G.Valid A T) (hv : A.Valid T) (k : Fin d) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ha : 0 ≤ a) (hb : b ≤ T)
    (ht : t ∈ Icc a b) :
    Change (A.M t) (Icc a b) t (fun s => G.energy A k s (F s)) (G.rate A k t (F t)) := by
  have hu := Icc_subset_Icc ha hb ht
  have hj := Delta.moving_axis_heat_change hv.dim (A.M t) (A.q t) k
    (h.axis _ hu).hasDerivWithinAt (h.derivative _ hu).hasDerivWithinAt (hf.2 t ht)
  have he := (hv.transport hn hf ha hb ht).sub (hj.scale (hasDerivWithinAt_const t (Icc a b) 2))
  obtain ⟨u,hj',he'⟩ := he
  refine ⟨u,hj',fun x => ?_⟩
  refine (he' x).trans ?_
  rw [rate,demand,heat_two]
  unfold charge diff Delta.beta
  ring

theorem energy_shift (G : Profile) (A : Scheme d) (k : Fin d)
    (t : ℝ) (f : Scalar d) (x : Space d) :
    G.energy A k t f x = A.energy t f x - 2*heat (G.shift k t) f x := by
  rw [shift,heat_trace]
  rfl

theorem Valid.zero (h : G.Valid A T) (k : Fin d) (f : Scalar d) :
    G.energy A k 0 f = G.toGauge.energy A 0 f := by
  funext x
  simp only [energy,diff,Delta.Gauge.energy,h.initial,h.origin,zero_mul,mul_zero,sub_zero,
    add_zero]

#print axioms Valid.transport
#print axioms Valid.zero
end Profile

end SplitHeat
end Dual
end
end Landau.Sharp
