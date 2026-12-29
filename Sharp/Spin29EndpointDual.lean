module
public import Sharp.Spin29RunningTransport
public import Sharp.Spin29FisherClosure
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

namespace Dual

theorem endpoint_weak_dual {T K E R : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hquad : ∀ r : ℝ, 0 ≤ E - 2*r*T*R + r^2*K) : T^2*R^2 ≤ K*E := by
  by_cases hKpos : 0 < K
  · have hq := hquad (T*R/K)
    have hmul := mul_nonneg hKpos.le hq
    field_simp [ne_of_gt hKpos] at hmul
    nlinarith [hmul]
  · have hKzero : K = 0 := le_antisymm (le_of_not_gt hKpos) hK
    have hE : 0 ≤ E := by simpa using hquad 0
    by_contra htarget
    have hRne : R ≠ 0 := by
      intro hR
      subst R
      nlinarith [mul_nonneg hK hE]
    have hq := hquad ((E+1)/(2*T*R))
    rw [hKzero] at hq
    have hden : 2*T*R ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hT.ne') hRne
    have hcancel : 2*((E+1)/(2*T*R))*T*R = E+1 := by
      field_simp [hden]
    rw [hcancel] at hq
    norm_num at hq

theorem running_endpoint_weak {d : ℕ} {ν : Curve d} {i j : Fin d}
    {T K : ℝ} {F : ℝ → Scalar d} (hT : 0 < T) (hK : 0 ≤ K)
    (hquad : ∀ r : ℝ,
      0 ≤ spinEnergy ν F T - 2*r*T*spinRotation ν F i j T + r^2*K) :
    T^2*(spinRotation ν F i j T)^2 ≤ K*spinEnergy ν F T := by
  exact endpoint_weak_dual hT hK hquad

theorem angular_fisher_of_running_paths {d : ℕ} {u : Space d → ℝ}
    {ν : Curve d}
    [IsProbabilityMeasure (law u)] (h : Tails (law u)) (hd : Detect (law u))
    (hu : TagFields u) {i j : Fin d} {T K : ℝ} (hT : 0 < T) (hK : 0 ≤ K)
    (hνT : ν T = law u)
    (hpaths : ∀ {n : ℕ} (f : Scalar d), Poly n f →
      ∃ F : ℝ → Scalar d, F T = f ∧
        (∀ s, Poly n (F s)) ∧
        (∀ r : ℝ, 0 ≤ spinEnergy ν F T -
          2*r*T*spinRotation ν F i j T + r^2*K)) :
    ∫ x, (rot i j u x)^2 ∂law u ≤ K/T^2 := by
  apply angular_fisher_of_polynomial_closure h hd hu
  intro n f hf
  obtain ⟨F,hFT,hF,hquad⟩ := hpaths f hf
  have hdual := running_endpoint_weak hT hK hquad
  have hdual' : T^2*(∫ x, rot i j f x ∂law u)^2 ≤
      K*(∫ x, f x^2 ∂law u) := by
    simpa [spinEnergy,spinRotation,hFT,hνT] using hdual
  have hT2 : 0 < T^2 := sq_pos_of_pos hT
  have hdiv := div_le_div_of_nonneg_right hdual' hT2.le
  have hout : (∫ x, rot i j f x ∂law u)^2 ≤
      K/T^2*(∫ x, f x^2 ∂law u) := by
    field_simp [ne_of_gt hT2] at hdiv ⊢
    nlinarith [hdiv]
  exact hout

end Dual
end
end Landau.Sharp
