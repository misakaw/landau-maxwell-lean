module
public import Sharp.Pulse28Equation
public import Sharp.AngleLaw28Time
public import Sharp.Arc28Done
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

/-- Uniform consistency in physical time, down to the initial Dirac mass. -/
theorem time_test : TimeTest := by
  intro δ hd Z T R ε hε
  let ξ := PlaneTilt.kernel 0 δ Z
  let F := fun t => transform (ξ t)
  let G := fun t k => expected δ t 0 k (ξ t)
  have hg : ContinuousOn (fun p : ℝ × Space 2 => G p.1 p.2)
      (Icc 0 T ×ˢ frequencies R) := cont_base (joint_test _ hd Z T R)
  have hl := Arc.physical_linear 0 hd Z
  have bal (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
      (k) (hk : k ∈ frequencies R) :
      F b k-F a k = ∫ u in a..b, G u k :=
    complex_interval hd hl k ha hab ((fix_frequency (F:=G) hg hk).mono
      (Icc_subset_Icc le_rfl hb))
  obtain ⟨η,hη,hr⟩ := complexWeakEuler_nonneg_uniform (compact_frequencies R)
    (T:=T) F G hg bal hε
  exact ⟨η,hη,fun t ht τ hτ he k hk => hr t τ k ht hτ he hk⟩

theorem physical_weak : Arc.WeakLimit := kernel_limit time_test

theorem planar : Twin.bestConstant 2 = 3 := Arc.planar_of_weak physical_weak Arc.Bayes.calculus

#print axioms time_test
#print axioms physical_weak
#print axioms planar

end Pulse

end
end Landau.Sharp
