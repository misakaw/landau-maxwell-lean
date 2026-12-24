module

public import Landau.FourierBridgeSecond
public import Landau.FourierEdges

@[expose] public section

namespace Landau.FourierBridge
open MeasureTheory
open Landau.Fourier
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

def modeSecondMass (g : Plane → ℝ) (n : ℤ) : ℝ :=
  ∫ x : Plane, ‖P2mode g n x‖ ^ 2 ∂volume

def modePairIntegral (g : Plane → ℝ) (n : ℤ) : ℝ :=
  ∫ x : Plane, deltaPairMode g n x ∂volume

theorem Pmode_reflect (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) (x : Plane) :
    Pmode g (-n) x = star (Qmode g n x) := by
  have hfun := coeffField_reflect_fun g n
  have hd := coeffField_differentiable g hg n
  unfold Pmode Qmode
  rw [hfun, conjugate_D hd x (Velocity.e 0), conjugate_D hd x (Velocity.e 1)]
  simp [Complex.conj_I]

theorem Qmode_reflect (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) (x : Plane) :
    Qmode g (-n) x = star (Pmode g n x) := by
  have hfun := coeffField_reflect_fun g n
  have hd := coeffField_differentiable g hg n
  unfold Pmode Qmode
  rw [hfun, conjugate_D hd x (Velocity.e 0), conjugate_D hd x (Velocity.e 1)]
  simp [Complex.conj_I,sub_eq_add_neg]

theorem modeMass_reflect (g : Plane → ℝ) (n : ℤ) :
    modeMass g (-n) = modeMass g n := by
  unfold modeMass
  apply integral_congr_ae
  filter_upwards [] with x
  rw [coeffField_reflect g n x, norm_star]

theorem deltaPairMode_reflect (g : Plane → ℝ) (hg : ContDiff ℝ ∞ g) (n : ℤ) (x : Plane) :
    deltaPairMode g (-n) x = deltaPairMode g n x := by
  have hP := Pmode_reflect g hg (n + 1) x
  have hQ := Qmode_reflect g hg (n - 1) x
  have h1 : -n - 1 = -(n + 1) := by omega
  have h2 : -n + 1 = -(n - 1) := by omega
  unfold deltaPairMode
  rw [h1, h2, hP, hQ]
  simp only [star_star]
  rw [mul_comm]

theorem positive_pair_bound (g : Plane → ℝ) (h : Velocity.FourierDomain 0 1 g)
    (n : ℤ) :
    |∫ x : Plane, deltaPairMode g n x ∂volume| ≤
      Real.sqrt ((∫ x : Plane, ‖P2mode g (n - 1) x‖ ^ 2 ∂volume) * modeMass g (n + 1)) := by
  let u : Plane → ℂ := Pmode g (n - 1)
  let v : Plane → ℂ := coeffField g (n + 1)
  have hu : Differentiable ℝ u := Pmode_differentiable g h.smooth (n - 1)
  have hv : Differentiable ℝ v := coeffField_differentiable g h.smooth (n + 1)
  have cu : ∀ i, Continuous (fun x => fderiv ℝ u x (Velocity.e i)) := by
    intro i
    exact Pmode_coordDeriv_continuous g h.smooth (n - 1) i
  have cv : ∀ i, Continuous (fun x => fderiv ℝ v x (Velocity.e i)) := by
    intro i
    exact coeffField_coordDeriv_continuous g h.smooth (n + 1) i
  have iu : MemLp u 2 volume := Pmode_memLp g h (n - 1)
  have iv : MemLp v 2 volume := coeffField_memLp g h (n + 1)
  have ip : MemLp (plusOp u) 2 volume := P2mode_memLp g h (n - 1)
  have iq : MemLp (minusOp v) 2 volume := Qmode_memLp g h (n + 1)
  have hp := pair_bound hu hv cu cv iu iv ip iq
  have heq : (fun x : Plane => (u x * star (minusOp v x)).re) =
      deltaPairMode g n := by
    funext x
    rfl
  have hm : (fun x : Plane => ‖plusOp u x‖ ^ 2) =
      fun x => ‖P2mode g (n - 1) x‖ ^ 2 := by funext x; rfl
  have hmass : (∫ x : Plane, ‖v x‖ ^ 2 ∂volume) = modeMass g (n + 1) := rfl
  rw [heq, hm, hmass] at hp
  exact hp
