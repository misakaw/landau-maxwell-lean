module
public import Sharp.Pulse28Compact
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

variable {ξ : Curve 2} {T q : ℝ} {Z : Space 2}

/-- First-order estimate for the actual time evolution on a bounded
frequency set, including a zero step. -/
def TimeEstimate (ξ : Curve 2) (δ T R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ t ∈ Icc 0 T, ∀ τ ∈ Ico (0:ℝ) η, t+τ ≤ T → ∀ k ∈ frequencies R,
      ‖transform (ξ (t+τ)) k - transform (ξ t) k - (τ:ℂ)*expected δ t 0 k (ξ t)‖ ≤ ε*τ

theorem compare (hp : ∀ t, 0 ≤ t → IsProbabilityMeasure (ξ t))
    (hs : ContinuousOn (joined ξ δ) (domain T R)) (ht : TimeEstimate ξ δ T R) :
    Consistent (fun t => transform (ξ t)) δ T R := by
  intro ε hε
  obtain ⟨a,ha,hs⟩ := uniform_symbol hs (half_pos hε)
  obtain ⟨b,hb,ht⟩ := ht _ (half_pos hε)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro t h₀ τ hτ he k hk
  have hh := lt_min_iff.mp hτ.2
  have hm := hs t h₀ τ ⟨hτ.1,hh.1⟩ k hk
  have hn := ht t h₀ τ ⟨hτ.1,hh.2⟩ he k hk
  have := hp t h₀.1
  have hid :
      jump δ t τ (transform (ξ t)) k-transform (ξ (t+τ)) k =
        (τ:ℂ)*(expected δ t τ k (ξ t)-expected δ t 0 k (ξ t)) -
          (transform (ξ (t+τ)) k-transform (ξ t) k-(τ:ℂ)*expected δ t 0 k (ξ t)) := by
    rw [mul_sub,← jump_expected δ t hτ.1]
    ring
  rw [hid]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hτ.1]
  linarith only [hn,mul_le_mul_of_nonneg_left hm hτ.1]

theorem iteration (hp : ∀ t, 0 ≤ t → IsProbabilityMeasure (ξ t))
    (hinit : ξ 0 = Measure.dirac Z)
    (hq : q ∈ Icc (1/2:ℝ) 1) (hd : δ ∈ Icc (0:ℝ) 1)
    (hs : ContinuousOn (joined ξ δ) (domain (-Real.log q) R))
    (ht : TimeEstimate ξ δ (-Real.log q) R) (hk : frequencyEnergy k ≤ R) :
    Tendsto (fun N => arcFourierIter q δ N Z N k) atTop
      (𝓝 (transform (ξ (-Real.log q)) k)) := by
  apply arcFourierIter_tendsto (fun t => transform (ξ t)) q δ R Z hq hd _ (mesh hq (compare hp hs ht)) k hk
  intro w
  rw [hinit,transform,integral_dirac]

#print axioms compare
#print axioms iteration

end Pulse

end
end Landau.Sharp
