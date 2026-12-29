module
public import Sharp.TriPulse28Uniform
public import Sharp.TriPulse28Contract
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

open TriLaw (characteristic generator)
variable {μ : Measure V} {X : V} {T R : ℝ}

def Euler (μ : Measure V) (X : V) (T R : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ t ∈ Icc 0 T, ∀ h ∈ Ico (0:ℝ) r, t + instant (1-h) ≤ T →
      ∀ k ∈ disk R,
      ‖characteristic μ X k (t + instant (1-h)) - characteristic μ X k t -
        (h:ℂ) * (2 * generator μ X k t)‖ ≤ h * ε

theorem consistency (hμ : Standard μ) (ha : Aligned μ δ η) (he : Euler μ X T R) :
    Consistency δ η T R (fun t k => characteristic μ X k t) := by
  intro ε hε
  obtain ⟨a,ha',hs⟩ := uniform_jump hμ ha X T R (half_pos hε)
  obtain ⟨b,hb,ht⟩ := he _ (half_pos hε)
  refine ⟨min a b,lt_min ha' hb,?_⟩
  intro t h₀ h hh hl θ k hk
  have hm := hs t h₀ h ⟨hh.1,(lt_min_iff.mp hh.2).1⟩ θ k hk
  have hn := ht t h₀ h ⟨hh.1,(lt_min_iff.mp hh.2).2⟩ hl _ (tilt_disk hk θ)
  have heq (x y u v : ℂ) : x-y = (x-u-v)-(y-u-v) := by ring
  rw [heq _ _ (characteristic μ X (tilt θ k) t)
    ((h:ℂ) * (2 * generator μ X (tilt θ k) t))]
  exact (norm_sub_le _ _).trans ((add_le_add hm hn).trans_eq (by ring))

theorem characteristic_first (μ : Measure V) (X k : V) :
    characteristic μ X k 0 = TriLaw.wave k X := by
  rw [TriLaw.characteristic,tagLaw,Landau.Velocity.Walk.System.curve_zero,integral_dirac]

#print axioms consistency
#print axioms characteristic_first

end TriPulse
end
end Landau.Sharp
