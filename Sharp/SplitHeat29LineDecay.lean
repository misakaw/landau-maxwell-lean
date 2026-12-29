module
public import Sharp.SplitHeat29LineTimes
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

variable {τ σ : ℕ → ℝ} {z : ℝ}

def decay (a x : ℝ) := if x = 0 then a else (1-Real.exp (-a*x))/x

theorem decay_cont (a : ℝ) : ContinuousWithinAt (decay a) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt,show decay a 0 = a by simp [decay] ]
  have he : HasDerivAt (fun x => 1-Real.exp (-a*x)) a 0 := by
    apply ((((hasDerivAt_id' (0:ℝ)).const_mul (-a)).exp).const_sub 1).congr_deriv
    simp
  refine (Chord.first_limit (by simp) he).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  simp only [decay,ite_eq_right ht'.ne']

theorem Pair.exponent (h : Pair τ σ z) (a : ℝ) :
    Tendsto (fun m => Real.exp (a*(σ m-τ m))) atTop (𝓝 1) := by
  simpa only [sub_zero,mul_zero,Real.exp_zero] using
    ((h.s0.sub h.T0).const_mul a).rexp

theorem Pair.drop (h : Pair τ σ z) (a : ℝ) :
    Tendsto (fun m => (1-Real.exp (a*(σ m-τ m)))/τ m)
      atTop (𝓝 ((1-z)*a)) := by
  have he := (decay_cont a).tendsto.comp h.remaining
  rw [show decay a 0 = a by simp [decay] ] at he
  refine ((h.ratio.const_sub 1).mul he).congr' (Eventually.of_forall fun m => ?_)
  change (1-σ m/τ m)*decay a (τ m-σ m) = (1-Real.exp (a*(σ m-τ m)))/τ m
  have ht := h.pos m
  by_cases hm : τ m = σ m
  · rw [← hm]
    simp [ht.ne']
  rw [decay,ite_eq_right (sub_ne_zero.mpr hm), show -a*(τ m-σ m) = a*(σ m-τ m) by ring]
  field_simp [sub_ne_zero.mpr hm]

#print axioms Pair.drop

end BeamModel

end SplitHeat
end Dual
end
end Landau.Sharp
