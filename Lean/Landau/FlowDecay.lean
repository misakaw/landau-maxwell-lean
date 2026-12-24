module

public import Landau.SourceBounds
public import Landau.Decay
public import Landau.HighVelocity

@[expose] public section

/-!
# Decay along the actual normalized Gaussian approximations

For d ≥ 3 this part uses no spectral assumption. It starts with a weak
equation in normalized coordinates and its second-moment evolution, and
computes the smoothed densities as explicit Gaussian integrals.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

variable {d : ℕ} {ν : Curve d} {r s a b : ℝ}

theorem high_static_estimate (hd : 3 ≤ d) : StaticEstimate d := by
  intro u hp hu ht
  exact hu.high_static hd ht

theorem all_static (hd : 2 ≤ d) (hs : d = 2 → PlanarSpectralEstimate) :
    StaticEstimate d := by
  by_cases he : d = 2
  · subst d
    exact planar_static (hs rfl)
  exact high_static_estimate (by omega)

theorem Envelope.dressed {V : Path d} (h : Envelope ν r s momentWeight V)
    (hw : NormalizedWeak ν) (hs : 0 < s) (ha : 0 ≤ a)
    (hc : ContinuousOn (fun z : Phase d => Real.exp (flowLog ν r s z.1 z.2)*V z.1 z.2)
      (window a b)) :
    Integrable (fun z : Phase d => Real.exp (flowLog ν r s z.1 z.2)*V z.1 z.2)
      (slab a b) := by
  have he (z : Phase d) (hz : z ∈ window a b) :
      Real.exp (flowLog ν r s z.1 z.2) * V z.1 z.2 = mix (ν z.1) r s z.2 * V z.1 z.2 := by
    let _ := (hw.normal _ (ha.trans hz.1.1)).prob
    rw [flowLog,exp_logMix _ _ hs]
  exact (h.integrable hw ha (hc.congr (fun z hz => (he z hz).symm))).congr
    (ae_window.mono fun z hz => (he z hz).symm)

def smoothedProduction (μ : Measure (Space d)) (r s : ℝ) :=
  production (logMix μ r s) (smoothedCoeff (diffusivity μ) r s) (order d)

namespace MomentFlow
variable (h : MomentFlow ν) (hrs : Rescaling r s)
include h hrs

theorem allowed (t : ℝ) (ht : 0 ≤ t) : Allowed (flowCoeff ν r s t) := by
  have hn := h.normal t ht
  let _ := hn.prob
  unfold flowCoeff
  rw [← hn.mixed_diffusion r h.dim hrs]
  exact (hn.mixed_standard r hrs).allowed h.dim

theorem smoothed (ha : 0 ≤ a) :
    SmoothedFlow (flowCoeff ν r s) (flowLog ν r s) a b := by
  have hw : window (d := d) a b ⊆ Ici (0:ℝ) ×ˢ univ :=
    prod_mono (fun _ ht => ha.trans ht.1) Subset.rfl
  have hu := h.joint_log r hrs.2.1
  have hm : ∀ i, ContinuousOn (fun t => flowCoeff ν r s t i) (Ici 0) := h.coeff_continuous
  have he := Envelope.gamma_bound ν r hrs.2.1 (h.allowed hrs)
  have hb := Envelope.finite_bound ν r hrs.2.1 (h.allowed hrs)
  exact h.to_smoothedFlow hrs ha (fun t ht => h.prepared r hrs.2.1 (ha.trans ht.1))
    (he.dressed h.toNormalizedWeak hrs.2.1 ha ((hu.energy_cont hm).mono hw))
    (hb.dressed h.toNormalizedWeak hrs.2.1 ha ((hu.gain_cont hm).mono hw))

theorem smoothed_nonneg (ha : 0 ≤ a) : 0 ≤ smoothedProduction (ν a) r s :=
  (h.smoothed (b := a) hrs ha).nonneg (left_mem_Icc.mpr le_rfl)

theorem smoothed_decay (hS : StaticEstimate d) (ha : 0 ≤ a) (hab : a ≤ b) :
    smoothedProduction (ν b) r s ≤
      decayProfile (128*(d:ℝ)) (b-a) (smoothedProduction (ν a) r s) :=
  (h.smoothed hrs ha).decay hab hS

theorem high_decay (hd : 3 ≤ d) (ha : 0 ≤ a) (hab : a ≤ b) :
    smoothedProduction (ν b) r s ≤
      decayProfile (128*(d:ℝ)) (b-a) (smoothedProduction (ν a) r s) :=
  h.smoothed_decay hrs (high_static_estimate hd) ha hab

end MomentFlow
end
end Landau.Velocity
