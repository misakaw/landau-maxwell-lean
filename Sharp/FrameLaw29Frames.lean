module
public import Sharp.Orientation29Axis
public import Sharp.FrameLaw29Uniform
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace FrameLaw
variable {d : ℕ}

open Landau.Sharp.Dual Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Grid)
open Flex (Mat)
open scoped Matrix BigOperators
open Branch (Word)
open Roll (Pair)
open Dual.SplitHeat.BeamModel (beta)
open Landau.Velocity.Walk
variable {k : Fin d} {T : ℝ} {G : ℕ → Grid T} {x z : Space d}

abbrev Frame (k : Fin d) := {P : Fin d → Fin d → ℝ // Hinge.Fixed k (Matrix.of P)}

def matrix (O : Frame k) : Mat d := Matrix.of O.val

theorem fixed (O : Frame k) : Hinge.Fixed k (matrix O) := O.property

theorem continuous_matrix (k : Fin d) : Continuous (matrix (k:=k)) :=
  continuous_subtypeVal (p:=fun P : Fin d → Fin d → ℝ => Hinge.Fixed k (Matrix.of P))

instance (k : Fin d) : CompactSpace (Frame k) :=
  isCompact_iff_compactSpace.mp
    (show IsCompact {P : Fin d → Fin d → ℝ | Hinge.Fixed k (Matrix.of P)} from
      Hinge.fixed_compact k)

def finalFrame (k : Fin d) (g : Grid T) (c : Word g.size (Pair d)) : Frame k :=
  ⟨fun i j => Orientation.last k g c i j,Hinge.course_fixed _ _ _ _⟩

def Converges (G : ℕ → Grid T) (μ : Measure (Frame k)) : Prop :=
  ∀ f : Frame k → ℝ, Continuous f →
    Tendsto (fun n => 𝔼 c, f (finalFrame k (G n) c)) atTop (𝓝 (∫ O, f O ∂μ))

theorem subsequence (G : ℕ → Grid T) (k : Fin d) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : Measure (Frame k),
      IsProbabilityMeasure μ ∧ Converges (G ∘ φ) μ := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  obtain ⟨φ,hφ,μ,hμ⟩ := empirical_subseq (W:=fun n => Word (G n).size (Pair d))
    (fun n => finalFrame k (G n))
  exact ⟨φ,hφ,μ,μ.property,hμ⟩

variable {μ : Measure (Frame k)}

theorem Converges.first (hμ : Converges G μ) (hd : 4 ≤ d) (hg : March.Fine G)
    (hx : x k = 0) (z : Space d) :
    (∫ O, (matrix O *ᵥ x) ⬝ᵥ z ∂μ) = Vista.rho (beta d) T * (x ⬝ᵥ z) := by
  have hc : Continuous (fun O : Frame k => (matrix O *ᵥ x) ⬝ᵥ z) := by
    have hO := continuous_matrix k
    unfold dotProduct
    fun_prop
  exact tendsto_nhds_unique (hμ _ hc) (Orientation.first_axis hd hg hx z)

theorem Converges.axial (hμ : Converges G μ) (hd : 2 ≤ d) (hg : March.Fine G)
    (hx : x k = 0) :
    (∫ O, ((matrix O *ᵥ x) ⬝ᵥ x)^2 ∂μ) =
      (beta d + (1-beta d)*(1-scale T))*(x ⬝ᵥ x)^2 := by
  have hc : Continuous (fun O : Frame k => ((matrix O *ᵥ x) ⬝ᵥ x)^2) := by
    have hO := continuous_matrix k
    unfold dotProduct
    fun_prop
  exact tendsto_nhds_unique (hμ _ hc) (Orientation.axial hd hg hx)

#print axioms subsequence
#print axioms Converges.first
#print axioms Converges.axial

end FrameLaw
end
end Landau.Sharp
