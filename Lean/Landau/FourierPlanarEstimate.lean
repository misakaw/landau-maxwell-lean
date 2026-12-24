module

public import Landau.FourierPlanarFinal

@[expose] public section

namespace Landau.FourierBridge
open MeasureTheory
open Landau.Fourier
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem modeSecondMass_summable (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    Summable (modeSecondMass g) := by
  have hs := complexCoeffField_masses_summable (P2 g) (P2_contDiff g h.smooth)
    (P2_memLp g h)
  have hshift : Summable (fun n : ℤ =>
      ∫ x : Plane, ‖complexCoeffField (P2 g) (n + 2) x‖ ^ 2 ∂volume) :=
    hs.comp_injective (Equiv.addRight (2 : ℤ)).injective
  apply hshift.congr
  intro n
  unfold modeSecondMass
  apply integral_congr_ae
  filter_upwards [] with x
  exact congrArg (fun z : ℂ => ‖z‖ ^ 2)
    (congrFun (P2mode_eq_complexCoeff g h.smooth n) x).symm

theorem angularWeight_mass_summable (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    Summable (fun n : ℤ => (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * modeMass g n) := by
  let F : Plane → ℝ := Velocity.rot 0 1 g
  let FF : Plane → ℝ := Velocity.rot 0 1 F
  have hF : ContDiff ℝ ∞ F := Velocity.smooth_rot 0 1 h.smooth
  have hFF : ContDiff ℝ ∞ FF := Velocity.smooth_rot 0 1 hF
  have hmassF (n : ℤ) : modeMass F n = (n : ℝ) ^ 2 * modeMass g n := by
    exact coeffField_spin_mass g h.smooth n
  have hmassFF (n : ℤ) : modeMass FF n = (n : ℝ) ^ 4 * modeMass g n := by
    calc
      modeMass FF n = (n : ℝ) ^ 2 * modeMass F n := coeffField_spin_mass F hF n
      _ = (n : ℝ) ^ 4 * modeMass g n := by rw [hmassF]; ring
  have hs2F := coeffField_masses_summable F hF h.spin
  have hs4F := coeffField_masses_summable FF hFF h.twice
  have hs2 : Summable (fun n : ℤ => (n : ℝ) ^ 2 * modeMass g n) := by
    exact hs2F.congr hmassF
  have hs4 : Summable (fun n : ℤ => (n : ℝ) ^ 4 * modeMass g n) := by
    exact hs4F.congr hmassFF
  exact (hs4.sub hs2).congr (fun n => by ring)

theorem planar_bound_01 (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g) :
    Velocity.FourierBound 0 1 g := by
  let a : ℤ → ℝ := modeSecondMass g
  let m : ℤ → ℝ := modeMass g
  let D : ℤ → ℝ := modePairIntegral g
  have ha : ∀ n, 0 ≤ a n := by
    intro n
    dsimp [a, modeSecondMass]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hm : ∀ n, 0 ≤ m n := by
    intro n
    dsimp [m, modeMass]
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hA : Summable a := modeSecondMass_summable g h
  have hG : Summable (fun n : ℤ => (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * m n) :=
    angularWeight_mass_summable g h
  have eM : Velocity.planeM 0 1 g / 4 = ∑' n : ℤ, a n := planeM_eq_P2mode_sum g h
  have eG : Velocity.planeG 0 1 g = 4 * ∑' n : ℤ,
      (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) * m n := planeG_eq_mode_sum g h
  have h0 : 4 * |D 0| ≤ Velocity.planeB 0 1 g / 2 := by
    exact first_mode_bound g h
  have hp : ∀ n, n ≠ 0 → |D n| ≤
      Real.sqrt (a ↑(lowEdge n).natAbs * m (highEdge n)) := by
    intro n hn
    exact pair_edge_bound g h n hn
  have hs : |4 * ∑' n : ℤ, D n| ≤ Velocity.planeB 0 1 g / 2 +
      Real.sqrt (Velocity.planeM 0 1 g * Velocity.planeG 0 1 g / 6) :=
    Landau.Fourier.reflected_estimate ha hm hA hG eM eG h0 hp
  have hpair : Velocity.planeDelta 0 1 g / 4 = ∑' n : ℤ, D n := by
    simpa only [D, modePairIntegral] using planeDelta_eq_pair_sum g h
  have hdelta : Velocity.planeDelta 0 1 g = 4 * ∑' n : ℤ, D n := by
    calc
      Velocity.planeDelta 0 1 g = 4 * (Velocity.planeDelta 0 1 g / 4) := by ring
      _ = 4 * ∑' n : ℤ, D n := congrArg (fun x : ℝ => 4 * x) hpair
  constructor
  · exact planeG_nonneg g h
  · rw [hdelta]
    exact hs

end
end Landau.FourierBridge
