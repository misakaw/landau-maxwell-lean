module
public import Sharp.Trace29PinVector
public import Sharp.PinForm29Center
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Interval BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace PinForm
variable {Ω : Type*} [MeasurableSpace Ω] {q : ℕ}

theorem centered_from_brownian (E : Ensemble Ω q) : Centered E := by
  apply centered_of_average E
  intro z
  let A (i : Fin q) (o : Ω) := z i * Trace29Pin.average (E.sample i) o
  have hscalar (i : Fin q) := Trace29Pin.average_scalar i E.brown
  have hcross (i j : Fin q) (hij : i ≠ j) :=
    Trace29Pin.average_cross_moment i j hij E.brown E.independent
  have hlin : linearPin E z = fun o => ∑ i : Fin q, A i o := by
    funext o
    simp [linearPin, A, Trace29Pin.average, dotProduct]
  have hmem : MemLp (linearPin E z) 2 E.law := by
    rw [hlin]
    exact memLp_finsetSum Finset.univ (fun i _ => (hscalar i).2.1.const_mul (z i))
  have hmean : (∫ o, linearPin E z o ∂E.law) = 0 := by
    rw [hlin, integral_finsetSum Finset.univ (fun i _ =>
      ((hscalar i).2.1.const_mul (z i)).integrable (by norm_num))]
    simp_rw [integral_const_mul, (hscalar _).2.2.1, mul_zero]
    simp
  have hpairInt (i j : Fin q) :
      (∫ o, A i o * A j o ∂E.law) =
        if i = j then (z i)^2 / 45 else 0 := by
    by_cases hij : i = j
    · subst j
      have he : (fun o => A i o * A i o) =
          fun o => (z i)^2 * (Trace29Pin.average (E.sample i) o)^2 := by
        funext o
        simp [A]
        ring
      rw [he, integral_const_mul]
      rw [(hscalar i).2.2.2]
      simp
      ring
    · have he : (fun o => A i o * A j o) =
          fun o => (z i * z j) *
            (Trace29Pin.average (E.sample i) o * Trace29Pin.average (E.sample j) o) := by
          funext o
          simp [A]
          ring
      rw [he, integral_const_mul, hcross i j hij]
      simp [hij]
  have hsq : (fun o => (linearPin E z o)^2) =
      fun o => ∑ i : Fin q, ∑ j : Fin q, A i o * A j o := by
    funext o
    rw [hlin]
    change (∑ i : Fin q, A i o) ^ 2 = _
    rw [pow_two]
    simp only [Fintype.sum_mul_sum]
  have hpairIntegrable (i j : Fin q) : Integrable (fun o => A i o * A j o) E.law :=
    ((hscalar i).2.1.const_mul (z i)).integrable_mul
      ((hscalar j).2.1.const_mul (z j))
  have hsqInt : (∫ o, (linearPin E z o)^2 ∂E.law) = r2 z / 45 := by
    rw [hsq, integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ => hpairIntegrable i j))]
    calc
      (∑ i : Fin q, ∫ o, ∑ j : Fin q, A i o * A j o ∂E.law) =
          ∑ i : Fin q, ∑ j : Fin q, ∫ o, A i o * A j o ∂E.law := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [integral_finsetSum Finset.univ (fun j _ => hpairIntegrable i j)]
      _ = ∑ i : Fin q, z i ^ 2 / 45 := by
        apply Finset.sum_congr rfl
        intro i hi
        simp_rw [hpairInt]
        simp
      _ = r2 z / 45 := by simp [r2, Finset.sum_div]
  exact ⟨hmem, hmean, hsqInt⟩

end PinForm
end
end Landau.Sharp
