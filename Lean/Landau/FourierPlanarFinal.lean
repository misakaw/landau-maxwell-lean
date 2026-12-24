module

public import Landau.FourierPlanar
public import Landau.FourierShift

@[expose] public section

namespace Landau.FourierBridge
open MeasureTheory
open Landau.Fourier
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

theorem modePairIntegral_reflect (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) :
    modePairIntegral g (-n) = modePairIntegral g n := by
  unfold modePairIntegral
  apply integral_congr_ae
  filter_upwards [] with x
  exact deltaPairMode_reflect g hg n x

theorem pair_edge_bound (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g)
    (n : ℤ) (hn : n ≠ 0) :
    |modePairIntegral g n| ≤ Real.sqrt
      (modeSecondMass g ↑(lowEdge n).natAbs * modeMass g (highEdge n)) := by
  exact Landau.Fourier.reflected_pair (m := modeMass g) (a := modeSecondMass g)
    (D := modePairIntegral g) (modeMass_reflect g)
    (modePairIntegral_reflect g h.smooth) (positive_pair_bound g h) n hn

theorem first_mode_bound (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    4 * |∫ x : Plane, deltaPairMode g 0 x ∂volume| ≤ Velocity.planeB 0 1 g / 2 := by
  let u : Plane → ℂ := coeffField g 1
  let A (n : ℤ) : ℝ := ∫ x : Plane, ‖Pmode g n x‖ ^ 2 ∂volume
  have hP := Pmode_memLp g h 1
  have hQ := Qmode_memLp g h 1
  have hnorm : A 1 = ∫ x : Plane, ‖Qmode g 1 x‖ ^ 2 ∂volume := by
    have hu : Differentiable ℝ u := coeffField_differentiable g h.smooth 1
    have cu : ∀ i, Continuous (fun x => fderiv ℝ u x (Velocity.e i)) := by
      intro i
      exact coeffField_coordDeriv_continuous g h.smooth 1 i
    have iu : MemLp u 2 volume := coeffField_memLp g h 1
    have ip : MemLp (plusOp u) 2 volume := by
      change MemLp (Pmode g 1) 2 volume
      exact hP
    have iq : MemLp (minusOp u) 2 volume := by
      change MemLp (Qmode g 1) 2 volume
      exact hQ
    have he := Landau.Fourier.norm_eq hu cu iu ip iq
    simpa [A, u, Pmode, Qmode, plusOp, minusOp] using he
  have hmirror : A (-1) = A 1 := by
    calc
      A (-1) = ∫ x : Plane, ‖Qmode g 1 x‖ ^ 2 ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with x
        have hq : Qmode g 1 x = star (Pmode g (-1) x) := by
          simpa using (congrArg star (Pmode_reflect g h.smooth 1 x)).symm
        change ‖Pmode g (-1) x‖ ^ 2 = ‖Qmode g 1 x‖ ^ 2
        rw [hq, norm_star]
      _ = A 1 := hnorm.symm
  let z : Plane → ℂ := Pmode g (-1)
  have hzInt : Integrable (fun x : Plane => ‖z x‖ ^ 2) volume := by
    exact (memLp_two_iff_integrable_sq_norm
      (Pmode_continuous g h.smooth (-1)).aestronglyMeasurable).1
      (Pmode_memLp g h (-1))
  have hdelta : (∫ x : Plane, deltaPairMode g 0 x ∂volume) =
      ∫ x : Plane, (z x * z x).re ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with x
    have hq : Qmode g 1 x = star (Pmode g (-1) x) := by
      simpa using (congrArg star (Pmode_reflect g h.smooth 1 x)).symm
    simp [deltaPairMode, z, hq]
  have habs : |∫ x : Plane, (z x * z x).re ∂volume| ≤ A (-1) := by
    have hpnt (x : Plane) : ‖(z x * z x).re‖ ≤ ‖z x‖ ^ 2 := by
      rw [Real.norm_eq_abs]
      calc
        |(z x * z x).re| ≤ ‖z x * z x‖ := Complex.abs_re_le_norm _
        _ = ‖z x‖ ^ 2 := by rw [norm_mul]; ring
    have ht := norm_integral_le_of_norm_le hzInt (ae_of_all _ hpnt)
    rw [Real.norm_eq_abs] at ht
    simpa [A, z] using ht
  have hsum := (planeB_hasSum g h).summable.sum_le_tsum ({-1, 1} : Finset ℤ)
    (fun n _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _))
  have hlow : 2 * A (-1) ≤ Velocity.planeB 0 1 g / 4 := by
    calc
      2 * A (-1) = 2 * A 1 := congrArg (fun r : ℝ => 2 * r) hmirror
      _ = ∑ n ∈ ({-1, 1} : Finset ℤ), (n : ℝ) ^ 2 * A n := by
        simp [A, hmirror]
        ring
      _ ≤ ∑' n : ℤ, (n : ℝ) ^ 2 * A n := hsum
      _ = Velocity.planeB 0 1 g / 4 := (planeB_hasSum g h).tsum_eq
  rw [hdelta]
  nlinarith [habs, hlow]

end
end Landau.FourierBridge
