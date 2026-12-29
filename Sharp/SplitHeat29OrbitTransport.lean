module
public import Sharp.SplitHeat29OrbitBound
public import Sharp.Aniso29Ready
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

variable {G : Profile} {A : Scheme d} {T : ℝ} {F : ℝ → Scalar d}

def energy (G : Profile) (A : Scheme d) (k : Fin d) (t : ℝ) (f : Scalar d) (x : Space d) :=
  G.energy A k t f x - (-1)*(A.u t*coldAction k f x)

theorem transport (h : G.Valid A T) (hv : Ready A k T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ha : 0 ≤ a) (hb : b ≤ T)
    (ht : t ∈ Icc a b) :
    Change (A.M t) (Icc a b) t (fun s => energy G A k s (F s)) (rate G A k t (F t)) := by
  have hu := Icc_subset_Icc ha hb ht
  have hj := Delta.cold_trace_scaled_change_of_ready hv hu (hf.2 t ht)
  have he := (h.transport hv.valid k hn hf ha hb ht).sub
    (hj.scale (hasDerivWithinAt_const t (Icc a b) (-1)))
  obtain ⟨u,hj',he'⟩ := he
  refine ⟨u,hj',fun x => ?_⟩
  refine (he' x).trans ?_
  rw [rate]
  unfold Delta.coldTrace Delta.coldRot Delta.coldDist Delta.rot2 Delta.beta coldAction mixed spread
  ring

#print axioms transport

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
