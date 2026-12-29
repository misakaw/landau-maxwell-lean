module
public import Sharp.TriPulse28Envelope
public import Sharp.HighLaw28UI
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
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

open scoped Real
variable {μ : Measure V} {X : V} {R T : ℝ}

def disk (R : ℝ) := {k : V | r2 k ≤ R}

theorem compact_disk (R : ℝ) : IsCompact (disk R) := by
  have hc : Continuous (fun k : V => r2 k) := by unfold r2; fun_prop
  let lo : V := fun _ => -(1+R)
  let hi : V := fun _ => 1+R
  apply (isCompact_Icc (a:=lo) (b:=hi)).of_isClosed_subset (isClosed_le hc continuous_const)
  intro k hk
  have he (i : Fin 3) : |k i| ≤ 1+R := (coord_bound i k).trans (add_le_add le_rfl hk)
  exact ⟨fun i => (abs_le.mp (he i)).1,fun i => (abs_le.mp (he i)).2⟩

abbrev Params := ℝ × ℝ × ℝ × V

def domain (T R : ℝ) : Set Params := Icc 0 1 ×ˢ Icc 0 T ×ˢ Icc (-π) π ×ˢ disk R

theorem compact_domain (T R : ℝ) : IsCompact (domain T R) :=
  isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod (compact_disk R)))

def test (δ η : ℝ) (u : Params × V) :=
  symbol δ η (Real.exp (-u.1.2.1/2)) u.1.1 u.1.2.2.1 u.1.2.2.2 u.2

def guardCost (δ η : ℝ) (u : Params) :=
  envelope δ η (Real.exp (-u.2.1/2)) u.1 u.2.2.1 u.2.2.2

def expected (μ : Measure V) (X : V) (δ η t h θ : ℝ) (k : V) :=
  ∫ x, symbol δ η (Real.exp (-t/2)) h θ k x ∂tagLaw μ X 1 t

def joined (μ : Measure V) (X : V) (δ η : ℝ) (u : Params) :=
  expected μ X δ η u.2.1 u.1 u.2.2.1 u.2.2.2

attribute [local fun_prop] symbol_cont envelope_cont

theorem joined_cont (hμ : Standard μ) (X : V) (δ η T R : ℝ) :
    ContinuousOn (joined μ X δ η) (domain T R) := by
  have hf : Continuous (test δ η) := by unfold test; fun_prop
  have hg : Continuous (guardCost δ η) := by unfold guardCost; fun_prop
  obtain ⟨C,hC⟩ := (compact_domain T R).bddAbove_image hg.continuousOn
  apply HighLaw28.tagLaw_parametric_complex_pairing_continuous (by decide : 2 ≤ 3)
    μ X hμ _ (compact_domain T R) (fun u => u.2.1) (by fun_prop) (fun _ hh => hh.2.1.1)
    (test δ η) hf C
  intro u hu x
  have he : guardCost δ η u ≤ C := hC (mem_image_of_mem _ hu)
  exact (symbol_bound _ _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_right he (add_nonneg zero_le_one (r2_nonneg x)))

theorem principal (θ : ℝ) : ∃ a ∈ Icc (-π) π, cold a = cold θ := by
  refine ⟨(θ : Real.Angle).toReal, abs_le.mp (Real.Angle.abs_toReal_le_pi _), ?_⟩
  rw [cold,cold,Real.Angle.cos_toReal,Real.Angle.sin_toReal,Real.Angle.cos_coe,
    Real.Angle.sin_coe]

theorem expected_eq {a : ℝ} (ha : cold a = cold θ) (μ : Measure V) (X : V)
    (δ η t h : ℝ) (k : V) :
    expected μ X δ η t h a k = expected μ X δ η t h θ k := by
  simp only [expected,symbol,tilt,ha]

#print axioms joined_cont
#print axioms principal

end TriPulse
end
end Landau.Sharp
