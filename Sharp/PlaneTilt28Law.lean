module
public import Sharp.PlaneTilt28Increment
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


open Landau.Dynamics Landau.Velocity.Atom
variable {η : Measure (Space 2)} {ε δ : ℝ} {j : Fin 2} {v : Space 2}

/-- This auxiliary measure only prescribes the matrix. The label whose
kernel entropy is tested can be arbitrary. -/
def exampleLaw (j : Fin 2) (δ : ℝ) :=
  law (logMix (Moving.frame j) (Real.sqrt (1-δ)) δ)

theorem example_correct (j : Fin 2) (hd : δ ∈ Ioo (0:ℝ) 1) :
    Standard (exampleLaw j δ) ∧ δ = diffusivity (exampleLaw j δ) j ∧
    MinDiffusion (exampleLaw j δ) (diffusivity (exampleLaw j δ) j) := by
  have hs : Standard (Moving.frame j) := Beams.standard j
  have hi := sub_pos.mpr hd.2
  have hr : Rescaling (Real.sqrt (1-δ)) δ := ⟨Real.sqrt_pos.mpr hi,hd.1,
    by rw [Real.sq_sqrt hi.le];ring⟩
  have hu : Standard (exampleLaw j δ) := hs.mixed_standard _ hr
  let _ := hs.prob
  have he : diagonal (exampleLaw j δ) j = 2-δ := by
    have h := (hs.mixed_second j (Real.sqrt (1-δ)) hd.1).value
    rw [Real.sq_sqrt hi.le,Blur.frame_diag] at h
    norm_num at h
    rw [Landau.Velocity.diagonal,rawMoment,exampleLaw]
    simp only [← sq]
    exact h.trans (by ring)
  have ha : δ = diffusivity (exampleLaw j δ) j := by
    rw [diffusivity,he]
    norm_num [order]
  refine ⟨hu,ha,?_⟩
  rw [← ha]
  refine ⟨hd.1.le,hd.2.le,fun i => ?_⟩
  by_cases hj : i=j
  · subst i;exact ha.le
  rw [PlaneMix.other hu hj,← ha]
  linarith only [hd.2]

theorem Screen.finite_gain (ha : Screen ε j t δ v) (hε : 0 < ε)
    (hr : Steps r) (hh : h ∈ Ioc 0 r) : h * price j t v < PlaneTilt.gain j t δ h v := by
  obtain ⟨hs,hj,_⟩ := example_correct j
    (show δ ∈ Ioo (0:ℝ) 1 from ⟨hε.trans ha.inner,ha.region.2.2.2.trans (by norm_num)⟩)
  exact hr ε j t δ v ha _ hs hj h hh

#print axioms example_correct
#print axioms Screen.finite_gain

end PlaneTilt

end
end Landau.Sharp
