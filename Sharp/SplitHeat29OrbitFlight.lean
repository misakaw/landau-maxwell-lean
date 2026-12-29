module
public import Sharp.SplitHeat29OrbitTransport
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

variable [NeZero d] {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

variable {F : ℝ → Scalar d} {K : Fin d → Fin d → ℝ → ℝ}

def velocity (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (z v : Space d)
    (k : Fin d) (t : ℝ) (f : Scalar d) :=
  Ray.expect μ z t (rate G A k t f) - 2*G.κ * Ray.change μ z v t (quad (A.q t)) 1

def fare (G : Profile) (A : Scheme d) (B : Cloud ι d) (j : ι) (k : Fin d) (t : ℝ) :=
  billAt G A k t (Velocity.diagonal (tagFlow B j t)) +
    turnAt G A k t (info (tagLogKernel B 0 t j)) +
    2*G.κ * Ray.change B.start (B.z j) (Shift.off k (B.z j)) t (quad (A.q t)) 1

theorem eq_value (h : G.Valid A T) (hv : Ready A k T) {z : Space d} (v : Space d)
    (hx : Trace A (tagLaw μ z 1) k T K)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) (ht : t ∈ Icc a b) :
    value G A μ z v k t (F t) =
      Ray.expect μ z t (energy G A k t (F t)) - 2*G.κ * Ray.action μ z v t (F t) := by
  obtain ⟨_,hj,_⟩ := h.transport hv.valid k hn hf ha hb ht
  have hi := hj.integrable hx.law (ha.trans ht.1)
  have he := ((hx.law.integrable (cold_poly k (hf.1 t)) t
    (ha.trans ht.1)).const_mul (A.u t)).const_mul (-1)
  unfold value Profile.value Ray.expect energy
  rw [integral_sub hi he,integral_const_mul,integral_const_mul]
  ring

theorem along_cont (h : G.Valid A T) (hv : Ready A k T) (hs : Standard μ)
    (hr : Rich μ) (hm : A.M = prescribed μ) {z : Space d} (v : Space d)
    (hx : Trace A (tagLaw μ z 1) k T K)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) :
    ContinuousOn (fun s => value G A μ z v k s (F s)) (Icc a b) := by
  have h₁ : ContinuousOn (fun s => Ray.expect μ z s (energy G A k s (F s))) (Icc a b) := by
    intro u hu
    obtain ⟨_,hj,_⟩ := transport h hv hn hf ha hb hu
    exact hj.mean_cont hx.law (fun _ ht => ha.trans ht.1) hu
  have he := fun t ht => eq_value h hv v hx ha hb hn hf (t:=t) ht
  rw [hm] at hf
  exact (h₁.sub (continuousOn_const.mul (Ray.action_cont hv.valid.dim hs hr ha hn hf z v))).congr he

#print axioms along_cont

end Orbit

end SplitHeat
end Dual
end
end Landau.Sharp
