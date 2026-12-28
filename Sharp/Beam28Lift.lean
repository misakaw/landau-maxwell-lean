module
public import Sharp.AtomicWindow
public import Sharp.TagSupport
public import Sharp.Mask28Rank
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ν : Curve 3} {t : ℝ}

namespace Dual

open Landau.Dynamics

variable {k : Fin 3}

/-- Uniform cap for every moment flow whose initial law is represented by a
finite cloud. The index type is arbitrary finite, so this includes every
finite support size. -/
def FiniteCloudCap (k : Fin 3) (t : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : Cloud ι 3), Standard A.start → AxialData A.start k →
    ∀ ξ : Curve 3, MomentFlow ξ → ξ 0 = A.start → ScaledD ξ t ≤ 4

/-- The finite-cloud cap lifts to arbitrary initial measures: a violation
would, by exact quadrature, produce a finite-support law with the same
coordinate second moments and a violating physical solution. -/
theorem finiteCloudCap_lift (E : Experiment 3) (ht : 0 < t) (hcap : FiniteCloudCap k t)
    (hv : MomentFlow ν) (hax : AxialData (ν 0) k) : ScaledD ν t ≤ 4 := by
  set_option linter.style.haveILetI false in
    letI : NeZero 3 := ⟨by norm_num⟩
  by_contra hbad
  have hexcess : 4 < ScaledD ν t := lt_of_not_ge hbad
  obtain ⟨ρ,hρ,hfew,hdiag,hviol⟩ := atomic_violation (E:=E) (d:=3) (by norm_num)
    hv ht (by norm_num) hexcess
  have haxρ : AxialData ρ k := by
    change Velocity.diagonal ρ k = (3:ℝ)
    rw [hdiag k]
    exact hax
  have : IsProbabilityMeasure ρ := hρ.prob
  obtain ⟨s,_,A,hA⟩ := FewAtoms.cloud hfew hρ.prob
  have hstdA : Standard A.start := by rw [hA]; exact hρ
  have haxA : AxialData A.start k := by rw [hA]; exact haxρ
  obtain ⟨hflow,he⟩ := E.velocity_solution hρ (by norm_num)
  have heA : (E.pathLaw ρ) 0 = A.start := he.trans hA.symm
  have hbound := hcap A hstdA haxA (E.pathLaw ρ) hflow heA
  exact (not_lt_of_ge hbound) hviol

#print axioms finiteCloudCap_lift

end Dual

end
end Landau.Sharp
