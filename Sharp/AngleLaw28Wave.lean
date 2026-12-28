module
public import Sharp.AngleLaw28Generator
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace AngleLaw28

def phase (k : Space 2) (v : Space 2) : ℝ := k 0*v 0+k 1*v 1

def rotateFreq (k : Space 2) : Space 2 := fun i => if i = 0 then k 1 else -k 0

theorem D_phase (k : Space 2) (i : Fin 2) (v : Space 2) :
    D i (phase k) v = k i := by
  fin_cases i
  · change D 0 (fun w => k 0*w 0+k 1*w 1) v = k 0
    rw [D_add 0 v (by fun_prop) (by fun_prop)]
    rw [D_mul 0 v (by fun_prop) (by fun_prop)]
    rw [D_mul 0 v (by fun_prop) (by fun_prop)]
    simp [D_const,D_coord]
  · change D 1 (fun w => k 0*w 0+k 1*w 1) v = k 1
    rw [D_add 1 v (by fun_prop) (by fun_prop)]
    rw [D_mul 1 v (by fun_prop) (by fun_prop)]
    rw [D_mul 1 v (by fun_prop) (by fun_prop)]
    simp [D_const,D_coord]

theorem D_neg (f : Space 2 → ℝ) (i : Fin 2) (v : Space 2) :
    D i (fun w => -f w) v = -D i f v := by
  unfold D
  simp

theorem D_cos_phase (k : Space 2) (i : Fin 2) (v : Space 2) :
    D i (fun w => Real.cos (phase k w)) v =
      -Real.sin (phase k v) * k i := by
  have hphase : DifferentiableAt ℝ (phase k) v := by
    unfold phase
    fun_prop
  have h := (Real.hasDerivAt_cos (phase k v)).comp_hasFDerivAt v hphase.hasFDerivAt
  change fderiv ℝ (Real.cos ∘ phase k) v (e i) = _
  rw [h.fderiv]
  have hdi : (fderiv ℝ (phase k) v) (e i) = k i := by
    change D i (phase k) v = k i
    exact D_phase k i v
  change -Real.sin (phase k v) * (fderiv ℝ (phase k) v) (e i) = _
  rw [hdi]

theorem D_sin_phase (k : Space 2) (i : Fin 2) (v : Space 2) :
    D i (fun w => Real.sin (phase k w)) v =
      Real.cos (phase k v) * k i := by
  have hphase : DifferentiableAt ℝ (phase k) v := by
    unfold phase
    fun_prop
  have h := (Real.hasDerivAt_sin (phase k v)).comp_hasFDerivAt v hphase.hasFDerivAt
  change fderiv ℝ (Real.sin ∘ phase k) v (e i) = _
  rw [h.fderiv]
  have hdi : (fderiv ℝ (phase k) v) (e i) = k i := by
    change D i (phase k) v = k i
    exact D_phase k i v
  change Real.cos (phase k v) * (fderiv ℝ (phase k) v) (e i) = _
  rw [hdi]

theorem D2_cos_phase (k : Space 2) (i : Fin 2) (v : Space 2) :
    D i (D i (fun w => Real.cos (phase k w))) v =
      -(k i)^2 * Real.cos (phase k v) := by
  have hcos : D i (fun w => Real.cos (phase k w)) =
      fun w => -Real.sin (phase k w) * k i := by
    funext w
    rw [D_cos_phase]
  rw [hcos,D_mul i v (by unfold phase; fun_prop) (by fun_prop),D_neg,D_sin_phase,D_const]
  ring

theorem D2_sin_phase (k : Space 2) (i : Fin 2) (v : Space 2) :
    D i (D i (fun w => Real.sin (phase k w))) v =
      -(k i)^2 * Real.sin (phase k v) := by
  have hsin : D i (fun w => Real.sin (phase k w)) =
      fun w => Real.cos (phase k w) * k i := by
    funext w
    rw [D_sin_phase]
  rw [hsin,D_mul i v (by unfold phase; fun_prop) (by fun_prop),D_cos_phase,D_const]
  ring

theorem rot_phase (k : Space 2) (v : Space 2) :
    rot 0 1 (phase k) v = phase (rotateFreq k) v := by
  unfold rot
  rw [D_phase,D_phase]
  unfold phase rotateFreq
  simp
  ring

theorem rot_rotate_phase (k : Space 2) (v : Space 2) :
    rot 0 1 (phase (rotateFreq k)) v = -phase k v := by
  rw [rot_phase]
  simp [phase,rotateFreq]
  ring

theorem rot_cos_phase (k : Space 2) (v : Space 2) :
    rot 0 1 (fun w => Real.cos (phase k w)) v =
      -Real.sin (phase k v) * phase (rotateFreq k) v := by
  unfold rot
  rw [D_cos_phase,D_cos_phase]
  simp [phase,rotateFreq]
  ring

theorem rot_sin_phase (k : Space 2) (v : Space 2) :
    rot 0 1 (fun w => Real.sin (phase k w)) v =
      Real.cos (phase k v) * phase (rotateFreq k) v := by
  unfold rot
  rw [D_sin_phase,D_sin_phase]
  simp [phase,rotateFreq]
  ring

theorem rot2_cos_phase (k : Space 2) (v : Space 2) :
    rot 0 1 (rot 0 1 (fun w => Real.cos (phase k w))) v =
      -(phase (rotateFreq k) v)^2 * Real.cos (phase k v) +
        phase k v * Real.sin (phase k v) := by
  have hfun : rot 0 1 (fun w => Real.cos (phase k w)) =
      fun w => -Real.sin (phase k w) * phase (rotateFreq k) w := by
    funext w
    exact rot_cos_phase k w
  have h₁ : ContDiff ℝ ∞ (fun w => -Real.sin (phase k w)) := by
    unfold phase
    fun_prop
  have h₂ : ContDiff ℝ ∞ (phase (rotateFreq k)) := by
    unfold phase rotateFreq
    fun_prop
  rw [hfun,rot_mul 0 1 v h₁ h₂,rot_neg (fun w => Real.sin (phase k w)) 0 1 v,
    rot_sin_phase,rot_rotate_phase]
  ring_nf

theorem rot2_sin_phase (k : Space 2) (v : Space 2) :
    rot 0 1 (rot 0 1 (fun w => Real.sin (phase k w))) v =
      -(phase (rotateFreq k) v)^2 * Real.sin (phase k v) -
        phase k v * Real.cos (phase k v) := by
  have hfun : rot 0 1 (fun w => Real.sin (phase k w)) =
      fun w => Real.cos (phase k w) * phase (rotateFreq k) w := by
    funext w
    exact rot_sin_phase k w
  have h₁ : ContDiff ℝ ∞ (fun w => Real.cos (phase k w)) := by
    unfold phase
    fun_prop
  have h₂ : ContDiff ℝ ∞ (phase (rotateFreq k)) := by
    unfold phase rotateFreq
    fun_prop
  rw [hfun,rot_mul 0 1 v h₁ h₂,rot_cos_phase,rot_rotate_phase]
  ring_nf

/-- Pointwise Fourier symbol of the true two-dimensional Maxwell generator. -/
theorem backward_cos_wave (M k : Space 2) (v : Space 2) :
    backward M (fun w => Real.cos (phase k w)) v =
      -(phase (rotateFreq k) v)^2 * Real.cos (phase k v) +
        2*phase k v*Real.sin (phase k v) -
          (∑ i, M i*(k i)^2)*Real.cos (phase k v) := by
  rw [backward_planar]
  have hdiff : ∑ i, M i * D i (D i (fun w => Real.cos (phase k w))) v =
      -(∑ i, M i*(k i)^2)*Real.cos (phase k v) := by
    simp only [Fin.sum_univ_two]
    rw [D2_cos_phase,D2_cos_phase]
    ring
  have heuler : v 0*D 0 (fun w => Real.cos (phase k w)) v +
      v 1*D 1 (fun w => Real.cos (phase k w)) v =
      -phase k v*Real.sin (phase k v) := by
    rw [D_cos_phase,D_cos_phase]
    simp [phase]
    ring
  rw [hdiff,rot2_cos_phase,heuler]
  ring

theorem backward_sin_wave (M k : Space 2) (v : Space 2) :
    backward M (fun w => Real.sin (phase k w)) v =
      -(phase (rotateFreq k) v)^2 * Real.sin (phase k v) -
        2*phase k v*Real.cos (phase k v) -
          (∑ i, M i*(k i)^2)*Real.sin (phase k v) := by
  rw [backward_planar]
  have hdiff : ∑ i, M i * D i (D i (fun w => Real.sin (phase k w))) v =
      -(∑ i, M i*(k i)^2)*Real.sin (phase k v) := by
    simp only [Fin.sum_univ_two]
    rw [D2_sin_phase,D2_sin_phase]
    ring
  have heuler : v 0*D 0 (fun w => Real.sin (phase k w)) v +
      v 1*D 1 (fun w => Real.sin (phase k w)) v =
      phase k v*Real.cos (phase k v) := by
    rw [D_sin_phase,D_sin_phase]
    simp [phase]
    ring
  rw [hdiff,rot2_sin_phase,heuler]
  ring

#print axioms backward_cos_wave

end AngleLaw28
end
end Landau.Sharp
