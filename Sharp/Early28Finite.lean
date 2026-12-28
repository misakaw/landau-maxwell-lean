module
public import Sharp.Early28Window
public import Sharp.Middle28D3MinDiff
public import Sharp.PeakReduce28Iterate
public import Sharp.Supremum
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Dual

open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace Early
open Delta
variable {μ₀ : Measure (Space 3)} {k i j : Fin 3} {T : ℝ}

open Landau.Velocity.Walk

/-- Only two non-degenerate scalar intervals remain. The velocities
themselves are not restricted to any bounded subset. -/
def FiniteTest (E : Experiment 3) (a b : ℝ) : Prop :=
  ∀ (m : ℕ), m ≤ 10 → ∀ (A : Cloud (Fin m) 3), Standard A.start →
    ∀ k : Fin 3, MinDiffusion A.start (diffusivity A.start k) →
    diffusivity A.start k ∈ Ioo b (1/5) → ∀ t ∈ Ioc a Three.gate,
      ScaledD (E.pathLaw A.start) t ≤ 4

theorem Window.interior (ha : Window a b) {E : Experiment 3} (h : FiniteTest E a b)
    {ξ : Curve 3} (hv : MomentFlow ξ) (ht : 0 < t) (hg : t ≤ Three.gate) :
    ScaledD ξ t ≤ 4 := by
  rcases le_or_gt t a with he|he
  · exact ha.early ξ hv.toNormalizedWeak.toWeak (hv.normal 0 le_rfl).normalized t ⟨ht,he⟩
  obtain ⟨k,hk⟩ := Small.min_exists hv
  rcases le_or_gt (diffusivity (ξ 0) k) b with hδ|hδ
  · exact ha.small hv hδ ht
  rcases le_or_gt (1/5) (diffusivity (ξ 0) k) with hl|hl
  · exact FastLateD3Min.cap_all hv
      ⟨by norm_num,by norm_num,fun i => hl.trans (hk.2.2 i)⟩ ht
  by_contra! hb
  obtain ⟨m,A,hm,hA,hd,hbad⟩ := atomic_violation_symmetric h3 E hv ht (by norm_num) hb
  have hx (i : Fin 3) : diffusivity A.start i = diffusivity (ξ 0) i := by
    rw [diffusivity,hd]
    rfl
  have hy : MinDiffusion A.start (diffusivity A.start k) := by
    unfold MinDiffusion
    simp only [hx]
    exact hk
  exact hbad.not_ge (h m (by norm_num at hm;exact hm) A hA k hy
    (by rw [hx];exact ⟨hδ,hl⟩) t ⟨he,hg⟩)

theorem Window.sufficient (ha : Window a b) {E : Experiment 3} (h : FiniteTest E a b)
    {ξ : Curve 3} (hv : MomentFlow ξ) (ht : 0 < t) : ScaledD ξ t ≤ 4 := by
  rcases le_total t Three.gate with he|he
  · exact ha.interior h hv ht he
  exact FastLateD3.actual_continue hv Three.gate_pos he Three.gate_scale.ge
    (ha.interior h hv Three.gate_pos le_rfl)

theorem Window.equivalence (ha : Window a b) (E : Experiment 3) :
    Twin.bestConstant 3 = 4 ↔ FiniteTest E a b := by
  have hx := atomic_iff E h3
  rw [show ((3:ℕ):ℝ)+1 = 4 by norm_num] at hx
  constructor
  · intro h m _ A hs _ _ _ t ht
    have : IsProbabilityMeasure A.start := hs.prob
    have hb := (supremum_iff h3).mp h.le _ (E.velocity_solution hs h3).1 _
      (ha.time.trans ht.1)
    exact hb
  intro h
  apply hx.mpr
  intro ρ hs _ t ht
  have : IsProbabilityMeasure ρ := hs.prob
  have hh := ha.sufficient h (E.velocity_solution hs h3).1 ht.1
  norm_num
  exact hh

#print axioms Window.equivalence

end Early

end Dual

end
end Landau.Sharp
