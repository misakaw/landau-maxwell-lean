module
public import Sharp.SplitHeat29Divergence
public import Sharp.SplitHeat29Weak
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
variable {n m l : ℕ} {f g : Space d → ℝ} {i j k : Fin d}

namespace SplitHeat
open Turn

variable {M p : Space d} {c u v : ℝ}

variable {I : ℝ}

theorem axial_square [IsProbabilityMeasure μ] (ht : Tails μ) (hb : ScoreBound μ i I)
    (hi : i ≠ k) (hp : 0 < p k) (hf : Poly n f) (c v : ℝ) :
    4*v*(∫ x, D i (rot i k (D k f)) x ∂μ) ≤
      (∫ x, axialBox k p c f x i ∂μ) +
      4*v*p k*(1/p i)*(∫ x, D i (D i f) x ∂μ) +
      p k*(2*v*c + 4*v^2*I) := by
  have hh := hb (current_poly k i p c hf) (2*v) _ hp
  have hx := ht.poly (((hf.dx k).spin i k).dx i)
  have hy := ht.poly ((hf.dx i).dx i)
  have he : (∫ x, D i (current k i p c f) x ∂μ) =
      (∫ x, D i (rot i k (D k f)) x ∂μ) -
        p k*((1/p i)*(∫ x, D i (D i f) x ∂μ) + c/2) := by
    simp_rw [current_divergence k i p c hf.smooth]
    have hz : Integrable (fun x => p k*((1/p i)*D i (D i f) x + c/2)) μ :=
      ((hy.const_mul (1/p i)).add (integrable_const (c/2))).const_mul (p k)
    rw [integral_sub hx hz,
      integral_const_mul,integral_add (hy.const_mul _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
  rw [he] at hh
  simp_rw [axialBox_eq hi]
  rw [integral_const_mul]
  linarith only [hh]

#print axioms axial_square

end SplitHeat
end Dual
end
end Landau.Sharp
