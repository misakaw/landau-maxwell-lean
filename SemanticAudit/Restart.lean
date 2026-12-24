module

public import SemanticAudit.Version
public import SemanticAudit.Examples

@[expose] public section

/-! Time translation and normalization of any weak solution. This module uses
neither an entropy estimate nor any existence or uniqueness theorem. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open Landau

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ : V d → ℝ} {s t m : ℝ}

/-- A new Cauchy problem starting at any nonnegative time. -/
theorem Weak.restart (hw : Weak f f₀) (hd : 2 ≤ d) (hs : 0 ≤ s) :
    Weak (fun u => f (s + u)) (f s) := by
  have hmap : MapsTo (fun u => s + u) (Ici (0:ℝ)) (Ici 0) :=
    fun _ hu => add_nonneg hs hu
  have hc : Continuous (fun u : ℝ => s + u) := continuous_const.add continuous_id
  refine ⟨by simp, fun _ hu => hw.slices _ (hmap hu),?_,?_,
    fun φ hφ hk => (hw.continuous φ hφ hk).comp hc.continuousOn hmap,
    fun φ hφ hk _ hu => hw.absolute φ hφ hk _ (hmap hu),?_⟩
  · have hq : QuasiMeasurePreserving (fun u => s+u) volume volume :=
      (measurePreserving_add_left volume s).quasiMeasurePreserving
    have hj := (joint_iff.mp hw.jointly).comp_quasiMeasurePreserving
      ((hq.restrict hmap).prodMap (QuasiMeasurePreserving.id volume))
    exact (joint_iff (f := fun u => f (s+u))).mpr hj
  · intro T hT
    obtain ⟨C,hC⟩ := hw.locally_bounded (s+T) (add_nonneg hs hT)
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    exact hC ⟨s+t, ⟨hmap ht.1,add_le_add_right ht.2 s⟩, rfl⟩
  intro φ hφ hk η hη
  have he : Velocity.TimeEquation (fun u => pairing (f (s+u)) φ)
      (fun u => B φ (f (s+u))) := by
    refine Velocity.TimeEquation.of_deriv
      ((hw.continuous φ hφ.continuous hk).comp hc.continuousOn hmap)
      ((hw.B_continuous hd hφ hk).comp hc.continuousOn hmap) ?_
    intro u hu
    have h₁ := hw.pair_deriv hd hφ hk (add_pos_of_nonneg_of_pos hs hu)
    simpa only [Function.comp_def,mul_one] using h₁.comp u ((hasDerivAt_id' u).const_add s)
  have h := he η ⟨hη.1,hη.2.1,hη.2.2⟩
  exact ⟨h.integrable,h.value⟩

/-- A normalized path for the entire physical half-line, including the input.
Both closed productions scale by the same positive finite constant. -/
theorem Weak.normalized_path (hw : Weak f f₀) (hd : 2 ≤ d) (hm : 0 < mass f₀) :
    ∃ g₀ : V d → ℝ, ∃ g : ℝ → V d → ℝ, Admissible g₀ ∧ Normalized g₀ ∧ Weak g g₀ ∧
      ∀ u, 0 ≤ u → Dcl (g (mass f₀ * u)) =
        (ENNReal.ofReal (mass f₀)⁻¹)^2 * Dcl (f u) := by
  have hi := (Paper.solution_iff hd).mp (weak_iff.mp hw)
  have hm' : (∫ v, f 0 v) = mass f₀ := integral_congr_ae hw.initial
  let v := Velocity.JQHL.positivePart f
  have hv : Velocity.DensitySolution v := hi.toSolution.asDensity (hm'.symm ▸ hm)
  have he : Velocity.initialMass v = mass f₀ := by
    unfold v
    rw [Velocity.initialMass,Velocity.JQHL.positivePart,Velocity.JQHL.rep_measure,
      (hi.slices 0 le_rfl).mass_eq,hm']
  obtain ⟨P,hg,hs⟩ := hv.normalize
  let u := P.densityFlow (Velocity.initialMass v)⁻¹ v
  let g := Velocity.ballDensity (Velocity.densityPath u)
  obtain ⟨hj,ha⟩ := Velocity.JQHL.joint_version hg
  have hb : Weak g (u 0) := weak_iff.mpr ((Paper.solution_iff hd).mpr hj)
  refine ⟨u 0,g,hb.input,standard_normalized_density (hg.slices 0 le_rfl) hs,hb,?_⟩
  intro t ht
  have ht' := mul_nonneg hm.le ht
  have ht₁ : Velocity.closedD (g (mass f₀*t)) = Velocity.closedD (u (mass f₀*t)) :=
    Velocity.closedD_congr (ha _ ht')
  have ht₂ : Velocity.closedD (v t) = Velocity.closedD (f t) :=
    Velocity.closedD_congr (hi.slices t ht).ae
  have ht₃ : Velocity.closedD (u (Velocity.initialMass v*t)) =
      (ENNReal.ofReal (Velocity.initialMass v)⁻¹)^2 * Velocity.closedD (v t) :=
    hv.at_scaled_time P ht
  rw [he,ht₂] at ht₃
  rw [Dcl_eq_closed (hb.slices _ ht'),ht₁,ht₃,Dcl_eq_closed (hw.slices _ ht)]

end
end Article
