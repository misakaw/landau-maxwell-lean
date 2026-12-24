module

public import Landau.QuadraticGenerator

@[expose] public section

/-! Integrating a subsolution on velocity space. This permits the
time derivative to be only locally integrable in the space variable. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {U V R : Path d} {M N : ℝ → Fin d → ℝ} {t b r s : ℝ}

def uncurried (U : Path d) (z : Phase d) := U z.1 z.2

theorem subsolution_mass (hb : 0 ≤ b) (hm : Coefficients M 0 b)
    (hc : ∀ i, ContinuousOn (fun u => M u i) (Ici 0)) (hu : Joint (Ici 0) U)
    (hr : Joint (Ici 0) R)
    (hd : ∀ x t, 0 < t → HasDerivAt (fun u => U u x) (R t x) t)
    (hsub : ∀ t, 0 ≤ t → ∀ x, R t x ≤ generator (fieldWeights M t) (U t) x)
    (hi : Integrable (uncurried U) (slab 0 b))
    (hi₀ : Integrable (U 0)) (hi₁ : Integrable (U b)) :
    (∫ x, U b x) ≤ ∫ x, U 0 x := by
  let G : Path d := fun u => generator (fieldWeights M u) (U u)
  have hw : window (d := d) 0 b ⊆ Ici (0:ℝ) ×ˢ univ :=
    prod_mono (fun _ ht => ht.1) Subset.rfl
  have hv : ContinuousOn (uncurried R) (window 0 b) := hr.cont.mono hw
  have hg : ContinuousOn (uncurried G) (window 0 b) :=
    (hu.generator_cont (fieldWeights_cont hc)).cont.mono hw
  have he (n : ℕ) : truncated (U b) n - truncated (U 0) n ≤
      ∫ z, boundary M (uncurried U) n z ∂slab 0 b := by
    have ht := local_time_integral (F := uncurried U) n hb (hu.cont.mono hw) hv
      (fun x t ht => hd x t ht.1)
    have hs := slice_mean_gen (q := order d) n hm hi
      (fun t ht => hu.smooth t ht.1) hg (fun _ _ _ => rfl)
    refine le_trans ht.ge (le_trans ?_ hs.le)
    apply integral_mono_ae (localized_integrable n hv) (localized_integrable n hg)
    filter_upwards [ae_window] with z hz
    exact mul_le_mul_of_nonneg_left (hsub _ hz.1.1 z.2)
      (show 0 ≤ cut n z.2 from bump.nonneg)
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto'
    ((truncated_tendsto hi₁).sub (truncated_tendsto hi₀)) (hm.boundary_limit hi) he)

def attenuate (d : ℕ) (t : ℝ) := Real.exp (-(d:ℝ)*t)
def damped (U : Path d) (t : ℝ) (x : Space d) := attenuate d t * (U t x * U t x)
def squareRate (M : ℝ → Fin d → ℝ) (U : Path d) (t : ℝ) (x : Space d) :=
  attenuate d t * (2*U t x * generator (fieldWeights M t) (U t) x - d*(U t x * U t x))

theorem damped_nonneg (U : Path d) (t : ℝ) (x : Space d) : 0 ≤ damped U t x :=
  mul_nonneg (Real.exp_pos _).le (mul_self_nonneg _)

theorem attenuate_joint : Joint (Ici 0) (fun t (_ : Space d) => attenuate d t) :=
  Joint.time (by unfold attenuate; fun_prop)

theorem Joint.damped_joint (hu : Joint (Ici 0) U) : Joint (Ici 0) (damped U) :=
  attenuate_joint.mul (hu.mul hu)

theorem Joint.rate_joint (hu : Joint (Ici 0) U)
    (hc : ∀ i, ContinuousOn (fun u => M u i) (Ici 0)) :
    Joint (Ici 0) (squareRate M U) :=
  attenuate_joint.mul (((hu.scale 2).mul (hu.generator_cont
    (fieldWeights_cont hc))).sub ((hu.mul hu).scale d))

theorem damped_derivative (x : Space d)
    (h : HasDerivAt (fun r => U r x) (generator (fieldWeights M t) (U t) x) t) :
    HasDerivAt (fun u => damped U u x) (squareRate M U t x) t := by
  have he : HasDerivAt (attenuate d) (attenuate d t * (-(d:ℝ))) t := by
    simpa only [mul_one,attenuate] using! (((hasDerivAt_id' t).const_mul (-(d:ℝ))).exp)
  have hh := he.mul (h.mul h)
  apply HasDerivAt.congr_deriv hh
  simp only [squareRate,Pi.mul_apply]
  ring

theorem damped_subsolution (hu : Joint (Ici 0) U) (hd : 2 ≤ d)
    (ht : 0 ≤ t) (hm : Allowed (M t)) (x : Space d) :
    squareRate M U t x ≤ generator (fieldWeights M t) (damped U t) x := by
  have hn (c : Channel d) : 0 ≤ fieldWeights M t c := by
    rcases c with i|⟨i,j⟩
    · exact hm.nonneg _
    · exact div_nonneg zero_le_one (mul_nonneg (by norm_num) (order_pos hd).le)
  exact generator_ineq _ _ (hu.smooth _ ht) hn _ (Real.exp_pos _).le

end
end Landau.Velocity
