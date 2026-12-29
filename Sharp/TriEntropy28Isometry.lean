module
public import Sharp.TriEntropy28Reflection
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriEntropy
open TriBayes TriGauss AngleMix

variable {n : ℕ} {w : Fin n → ℝ}

variable {C P : Fin n → TriGauss.Mat} {Y H V : Fin n → Point3}

theorem Proper.reflected_score (h : Proper w C) (Y : Fin n → Point3) (j : Fin 3) :
    Mean volume (∑ i, w i * ((C i)⁻¹ j j))
      (fun X => ∑ i, w i * kernel C Y i X * (field C Y i X j)^2) := by
  refine (Mean.univ fun i => (score_mean_two (h.spd i) (Y i) j j).scale (w i)).congr ?_
  intro X
  exact Finset.sum_congr rfl fun _ _ => by unfold field kernel; ring

theorem Proper.reflected_motion (h : Proper w C) (Y : Fin n → Point3) (H : Fin n → ℝ) :
    Mean volume (∑ i, w i * (H i)^2)
      (fun X => ∑ i, w i * kernel C Y i X * (H i)^2) := by
  have hn (i : Fin n) : Mean volume 1 (kernel C Y i) :=
    ⟨normal_integrable (h.spd i) (Y i),normal_integral (h.spd i) (Y i)⟩
  have hu := Mean.univ fun i => (hn i).scale (w i*(H i)^2)
  simp only [mul_one] at hu
  exact hu.congr fun _ => Finset.sum_congr rfl fun _ _ => by ring

theorem Proper.direct_quadratic (h : Proper w C) (Y : Fin n → Point3) (H : Fin n → ℝ)
    (j : Fin 3) (x : ℝ) :
    0 ≤ (∑ i, w i*(H i)^2)*(x*x) + 4*action w C Y (column j H)*x +
      ∑ i, w i * ((C i)⁻¹ j j) := by
  have hh := ((((h.reflected_motion Y H).scale (x*x)).add
    ((h.point Y (column j H)).scale (4*x))).add (h.reflected_score Y j)).add
      ((h.drift_zero Y (column j H)).scale (2*x))
  have ht : 0 ≤ (x*x)*(∑ i, w i*(H i)^2) + 4*x*action w C Y (column j H) +
      (∑ i, w i*((C i)⁻¹ j j)) + (2*x)*0 := by
    rw [← hh.value]
    refine integral_nonneg fun X => ?_
    exact (h.reflected Y H j x X).trans_eq (by ring)
  linarith only [ht]

/-- Orthogonal reflection in the observed sigma algebra gives the factor 4,
including the cases of zero prior weights and zero test velocities. -/
theorem Proper.direct_bound (h : Proper w C) (Y : Fin n → Point3) (H : Fin n → ℝ)
    (j : Fin 3) :
    (2*action w C Y (column j H))^2 ≤
      (∑ i, w i*(H i)^2)*(∑ i, w i * ((C i)⁻¹ j j)) := by
  have hh := discrim_le_zero (h.direct_quadratic Y H j)
  unfold discrim at hh
  linarith only [hh]

#print axioms Proper.direct_bound

end TriEntropy
end
end Landau.Sharp
