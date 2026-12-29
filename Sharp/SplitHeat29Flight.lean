module
public import Sharp.SplitHeat29Bound
public import Sharp.SplitHeat29Transport
public import Sharp.Drift28End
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

open Landau.Velocity.Walk

namespace Profile

variable [NeZero d] {G : Profile} {A : Scheme d} {T : ℝ}
    {ι : Type*} [Fintype ι] {B : Cloud ι d} {C : ℝ → ℝ}

variable {F : ℝ → Scalar d} {K : Fin d → Fin d → ℝ → ℝ}

def value (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (z v : Space d) (k : Fin d)
    (t : ℝ) (f : Scalar d) :=
  Ray.expect μ z t (G.energy A k t f) - 2*G.κ * Ray.action μ z v t f

def velocity (G : Profile) (A : Scheme d) (μ : Measure (Space d)) (z v : Space d)
    (k : Fin d) (t : ℝ) (f : Scalar d) :=
  Ray.expect μ z t (G.rate A k t f) - 2*G.κ * Ray.change μ z v t (quad (A.q t)) 1

def fare (G : Profile) (A : Scheme d) (B : Cloud ι d) (j : ι) (k : Fin d)
    (K : Fin d → Fin d → ℝ → ℝ) (t : ℝ) :=
  G.billAt A k t (Velocity.diagonal (tagFlow B j t)) +
    G.turnAt A k t (info (tagLogKernel B 0 t j)) K +
    2*G.κ * Ray.change B.start (B.z j) (Shift.off k (B.z j)) t (quad (A.q t)) 1

theorem along_cont (h : G.Valid A T) (hv : Ready A k T) (hs : Standard μ)
    (hr : Rich μ) (hm : A.M = prescribed μ) {z : Space d} (v : Space d)
    (hx : Trace A (tagLaw μ z 1) k T K)
    (ha : 0 ≤ a) (hb : b ≤ T) (hn : 2 ≤ n)
    (hf : Running A.M a b (source hn A.q) F) :
    ContinuousOn (fun s => G.value A μ z v k s (F s)) (Icc a b) := by
  have h₁ : ContinuousOn (fun s => Ray.expect μ z s (G.energy A k s (F s))) (Icc a b) := by
    intro u hu
    obtain ⟨_,hj,_⟩ := h.transport hv.valid k hn hf ha hb hu
    exact hj.mean_cont hx.law (fun _ ht => ha.trans ht.1) hu
  rw [hm] at hf
  exact h₁.sub (continuousOn_const.mul (Ray.action_cont hv.valid.dim hs hr ha hn hf z v))

theorem actual (hd : 2 ≤ d) (hs : Standard B.start) (hr : Rich B.start)
    (ht : 0 < t) (j : ι) (i : Fin d) :
    ScoreBound (tagFlow B j t) i (info (tagLogKernel B 0 t j) i) := by
  have hm : MinDiffusion B.start 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  have hu := tag_logs_of_deriv hd hs hm (fun l => tag_branch_derivative hd hs hm (B.z l)) ht j
  have hh := CommonLinear.prescribed_law hd hs (dirac_second (B.z j)) zero_lt_one
  have hh' : IsProbabilityMeasure (tagFlow B j t) := hh.prob _ ht.le
  have : IsProbabilityMeasure (law (tagLogKernel B 0 t j)) := hu.2 ▸ hh'
  have hx : Tails (law (tagLogKernel B 0 t j)) := hu.2 ▸ hr.tail (B.z j) t ht
  rw [hu.2]
  intro m g hg
  exact score_of_tag hu.1 hx i hg

#print axioms actual
end Profile

end SplitHeat
end Dual
end
end Landau.Sharp
