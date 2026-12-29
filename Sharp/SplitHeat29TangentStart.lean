module
public import Sharp.SplitHeat29TangentBook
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

namespace Tangent
open Turn Two Landau.Velocity.Walk BeamModel
variable {i j k : Fin d} {T δ : ℝ} {G : Profile} {p : Space d}

theorem book_covers (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d) (T : ℝ) :
    (gauge T (diffusivity μ k)).toGauge.start (evolve (target k T) T 0) μ k =
      book d T (diffusivity μ k) 0 := by
  rw [book_initial,Delta.Gauge.start,target,BeamModel.weights]
  let F := fun z => coldP d T 0*(1/2)^2*z
  let f := fun i => axis k (hotP d T 0) (coldP d T 0) i*(1/2)^2*
    (if i=k then 0 else Velocity.diagonal μ i)
  have hh : (∑ i, f i) = 0+order d*F (diffusivity μ k) := by
    apply combine_affine hd hs k F
    · simp [f]
    · intro i hi
      simp [f,axis,hi,F]
    · intro x
      unfold F
      ring
    rfl
  change (∑ i, f i) = _
  rw [hh]
  unfold F
  ring

theorem correction' (hd : 2 ≤ d) (k : Fin d) (T δ s : ℝ) :
    HasDerivAt (correction d T δ) (δ*(slopeBill d T s+1/100/T^2)) s := by
  apply (((account' hd k T s).add
    ((hasDerivAt_id' s).const_mul (1/100/T^2))).const_mul δ).congr_deriv
  rw [mul_one]

theorem book_cont (hd : 2 ≤ d) (k : Fin d) (δ : ℝ)
    (h : BeamModel.Trial d (trialHeat T) T (hotWeight T) (coldWeight T) (BeamModel.allowance d T)) :
    ContinuousOn (book d T δ) (Icc 0 T) :=
  (h.continuous hd (Beams.standard k) (line_standard hd k)).add
    (fun s _ => (correction' hd k T δ s).continuousAt.continuousWithinAt)

#print axioms book_covers
#print axioms book_cont

end Tangent

end SplitHeat
end Dual
end
end Landau.Sharp
