module
public import Sharp.LinearTight28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace CommonLinear

open Landau.Dynamics Landau.Velocity.Atom

variable {M : ℝ → Fin d → ℝ} {x : Space d} {f : Space d → ℝ} {C : ℝ}
    {ξ : Curve d}

theorem average_cont (h : LinearLaw M ν) (r : ℝ) (hf : GaussTerm f) :
    ContinuousOn (fun p : Phase d => Velocity.average (ν p.1) r f p.2) (Ici 0 ×ˢ univ) := by
  obtain ⟨C,_,hC⟩ := hf.fderiv_bound
  obtain ⟨B,_,hB⟩ := hf.bounded
  intro p hp
  have hc : Continuous (fun y => f (p.2-r • y)) := hf.smooth.continuous.comp
    (show Continuous (fun y => p.2-r • y) by fun_prop)
  have hu := bounded_cont h (C := B) hc (fun _ => hB _)
  have h₁ : ContinuousWithinAt (fun z : Phase d => Velocity.average (ν z.1) r f p.2)
      (Ici 0 ×ˢ univ) p :=
    hu.comp (continuous_fst.continuousOn (s := Ici 0 ×ˢ (univ : Set (Space d))))
      (fun _ hz => hz.1) p hp
  have h₂ : Tendsto (fun z : Phase d => C*dist p.2 z.2) (𝓝[Ici 0 ×ˢ univ] p) (𝓝 0) := by
    have hh : Continuous (fun z : Phase d => C*dist p.2 z.2) := by fun_prop
    simpa using hh.continuousWithinAt (s := Ici 0 ×ˢ (univ : Set (Space d))) (x := p) |>.tendsto
  apply h₁.tendsto.congr_dist
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h₂
  filter_upwards [self_mem_nhdsWithin] with z hz
  let _ := h.prob z.1 hz.1
  exact hf.average_diff p.2 z.2 r hC _

theorem joint (h : LinearLaw M ν) (r : ℝ) (hf : GaussTerm f) :
    Joint (Ici 0) (fun t => Velocity.average (ν t) r f) := by
  intro n
  induction n generalizing f with
  | zero =>
    refine ⟨fun t ht => ?_,average_cont h r hf⟩
    let _ := h.prob t ht
    exact hf.smooth_average _ _
  | succ n ih =>
    refine ⟨ih hf,fun i => (ih (hf.partialD i)).congr ?_⟩
    intro t ht x
    let _ := h.prob t ht
    exact congrFun (hf.D_average i r (ν t)).symm x

theorem regularized (h : LinearLaw M ν) (r : ℝ) (hs : 0 < s) :
    BoundedPath (flowDensity ν r s) := by
  refine ⟨joint h r (GaussTerm.normal hs),?_,?_,?_⟩
  · intro t ht x
    let _ := h.prob t ht
    exact (mix_pos x r (ν t) hs).le
  · intro t ht
    let _ := h.prob t ht
    exact mean_mix _ r hs
  · let C := (Real.sqrt (Real.pi * (2*s)))⁻¹ ^ d
    refine ⟨C,fun t ht x => ?_⟩
    let _ := h.prob t ht
    exact (integral_mono (integrable_kernel_right x r (ν t) hs)
      (integrable_const C) (fun y => gauss_bound (x-r • y) hs)).trans_eq (by simp)

#print axioms regularized

end CommonLinear

end
end Landau.Sharp
