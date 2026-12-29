module
public import Sharp.SplitHeat29Adjust
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

variable {I : ℝ}

/-- The deterministic translation of a hot-cold square. -/
def added (k i : Fin d) (p : Space d) (c e : ℝ) (f : Scalar d) (x : Space d) :=
  (-2*e)*current k i p c f x + p k*e^2

theorem added_poly (k i : Fin d) (p : Space d) (c e : ℝ) (hf : Poly n f) :
    Poly (n+1) (added k i p c e f) :=
  ((current_poly k i p c hf).smul _).add (Poly.const _ _)

theorem shifted_square [IsProbabilityMeasure μ] (ht : Tails μ) (hb : ScoreBound μ i I)
    (hi : i ≠ k) (hp : 0 < p k) (hf : Poly n f) (c v e : ℝ) :
    4*v*(∫ x, D i (current k i p c f) x ∂μ) ≤
      (∫ x, axialBox k p c f x i ∂μ) + (∫ x, added k i p c e f x ∂μ) + p k*(2*v)^2*I := by
  have hu := current_poly k i p c hf
  have hh := hb (hu.sub (Poly.const _ (p k*e))) (2*v) _ hp
  have he (x : Space d) :
      D i (fun y => current k i p c f y - p k*e) x = D i (current k i p c f) x := by
    rw [D_sub i x hu.smooth contDiff_const,D_const,sub_zero]
  have hx (x : Space d) : (1/p k)*(current k i p c f x - p k*e)^2 =
      axialBox k p c f x i + added k i p c e f x := by
    rw [axialBox_eq hi,added]
    field_simp
    ring
  simp_rw [he] at hh
  rw [← integral_const_mul (1/p k)] at hh
  simp_rw [hx] at hh
  rw [integral_add (ht.poly (axialBox_poly k i p c hf))
    (ht.poly (added_poly k i p c e hf))] at hh
  linarith only [hh]

theorem shifted_axial [IsProbabilityMeasure μ] (ht : Tails μ) (hb : ScoreBound μ i I)
    (hi : i ≠ k) (hp : 0 < p k) (hf : Poly n f) (c v e : ℝ) :
    4*v*(∫ x, D i (rot i k (D k f)) x ∂μ) ≤
      (∫ x, axialBox k p c f x i ∂μ) + (∫ x, added k i p c e f x ∂μ) +
      4*v*p k*(1/p i)*(∫ x, D i (D i f) x ∂μ) +
      p k*(2*v*c + 4*v^2*I) := by
  have hh := shifted_square ht hb hi hp hf c v e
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
  linarith only [hh]

#print axioms shifted_axial

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
