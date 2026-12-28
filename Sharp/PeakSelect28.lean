module
public import Sharp.PeakTime28
public import Sharp.PeakEntropy28
public import Sharp.PeakLabels28
public import Sharp.SharpShortTime28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable [NeZero d]

/-- A single limiting finite configuration and a positive limiting time
that capture an arbitrary strict excess over the short-time value. -/
theorem maximizing_clouds (hd : 2 ≤ d) (E : Experiment d)
    (hbest : (d:ℝ)+1 < Twin.bestConstant d) :
    ∃ m : ℕ, m ≤ d*d+d+2 ∧ ∃ (x : Point m d) (t : ℝ)
      (B : ℕ → Cloud (Fin m) d) (τ : ℕ → ℝ),
      0 < t ∧ scale t ≤ 13/16 ∧ (∀ n, 0 < τ n ∧ Standard (B n).start) ∧
      Tendsto τ atTop (𝓝 t) ∧ Tendsto (fun n => code (B n)) atTop (𝓝 x) ∧
      Tendsto (fun n => ScaledD (E.pathLaw (B n).start) (τ n)) atTop
        (𝓝 (Twin.bestConstant d)) := by
  obtain ⟨t,τ,ρ,ht,hc,hτ,hs,hb⟩ := maximizing_times E hd (sharp_short_time hd) hbest
  obtain ⟨m,hm,x,_,φ,B,hφ,hB,hx⟩ :=
    compact_labels (ρ := ρ) (fun n => (hs n).2.1) (fun n => (hs n).2.2)
  refine ⟨m,hm,x,t,B,τ ∘ φ,ht,hc,?_,hτ.comp hφ,hx,?_⟩
  · intro n
    rw [hB]
    exact ⟨(hs _).1,(hs _).2.1⟩
  · refine (hb.comp hφ).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply,hB]

#print axioms maximizing_clouds

end Peak

end
end Landau.Sharp
