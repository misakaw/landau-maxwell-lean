module

public import Landau.Weighted

@[expose] public section

/-!
# Fourth powers from second derivatives

An alternative cutoff proof of the two identities used in Section 2.
Testing against χ⁴ z³ first gives a uniform (non-sharp) fourth moment bound.
Once we know z² belongs to L² we can integrate the untruncated cube and
obtain the exact constant 9. This works for translations and rotations.
-/

namespace Landau.Velocity
open Filter Topology MeasureTheory
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

-- The proof uses pattern matching only, with no executable constructor index.
set_option genCtorIdx false in
inductive Direction (d : ℕ) where
  | shift (i : Fin d)
  | spin (i j : Fin d)

namespace Direction
variable {d : ℕ} (Y : Direction d) {u f g : Space d → ℝ}

def act : Direction d → (Space d → ℝ) → Space d → ℝ
  | .shift i => D i
  | .spin i j => rot i j

@[fun_prop] theorem smooth (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Y.act f) := by
  cases Y with
  | shift i => exact smooth_D i hf
  | spin i j => exact smooth_rot i j hf

theorem product (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (x : Space d) :
    Y.act (fun v => f v*g v) x = Y.act f x*g x + f x*Y.act g x := by
  cases Y with
  | shift i => exact D_mul i x hf hg
  | spin i j => exact rot_mul i j x hf hg

theorem power (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : Space d) :
    Y.act (fun v => f v ^ n) x = (n:ℝ)*f x^(n-1) * Y.act f x := by
  cases Y with
  | shift i => exact D_pow i x hf n
  | spin i j =>
    simp only [act,rot,D_pow _ _ hf]
    ring

theorem compact (hf : HasCompactSupport f) : HasCompactSupport (Y.act f) := by
  cases Y with
  | shift i => exact hf.fderiv_apply ℝ (e i)
  | spin i j =>
    exact ((hf.fderiv_apply ℝ (e j)).mul_left (f := fun x : Space d => x i)).sub
      ((hf.fderiv_apply ℝ (e i)).mul_left (f := fun x : Space d => x j))

theorem cancellation (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hi : Integrable f (law u)) :
    Cancel u (fun x => Y.act f x + Y.act u x * f x) := by
  cases Y with
  | shift i => exact cartesian i hu hf hi
  | spin i j => exact rotation i j hu hf

theorem cut_bound : ∃ C : ℝ, ∀ n x, |Y.act (cut n) x| ≤ C := by
  cases Y with
  | shift i =>
    obtain ⟨C,hC⟩ := D_cut_bound (d := d)
    exact ⟨C,hC i⟩
  | spin i j => exact ⟨0,fun n x => by simp [act,rot_cut]⟩

private theorem quartic_arithmetic (c t C z h : ℝ) (hc : 0 ≤ c) (hc₁ : c ≤ 1)
    (ht : |t| ≤ C) :
    (c^2*z^2)^2 ≤ (18*h^2 + 32*C^2*z^2) +
      2*((4*c^3*t*z^3 + c^4*(3*z^2*h)) + z*(c^4*z^3)) := by
  have hu : c^4 * h^2 ≤ h^2 :=
    mul_le_of_le_one_left (sq_nonneg h) (pow_le_one₀ hc hc₁)
  have hv : c^2 * t^2 * z^2 ≤ C^2*z^2 := by
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h₁ : t^2 ≤ C^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) ht 2
    exact (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hc hc₁)).trans h₁
  linarith only [hu,hv,sq_nonneg (c^2*z^2 + 3*c^2*h + 4*c*t*z),
    sq_nonneg (3*c^2*h - 4*c*t*z)]

private def probe (z : Space d → ℝ) (n : ℕ) (x : Space d) :=
  cut n x ^ 4 * z x ^ 3

private def localFourth (z : Space d → ℝ) (n : ℕ) (x : Space d) :=
  (cut n x ^ 2 * z x ^ 2)^2

private theorem compact_at_cut {n : ℕ} (h : ∀ x, cut n x = 0 → f x = 0) :
    HasCompactSupport f :=
  (cut_compact n).mono (fun x hx => Function.mem_support.mpr fun hx' =>
    Function.mem_support.mp hx (h x hx'))

private theorem probe_compact (z : Space d → ℝ) (n : ℕ) : HasCompactSupport (probe z n) :=
  compact_at_cut (n := n) (by intro x hx; simp [probe,hx])

private theorem test_inequality (hu : ContDiff ℝ ∞ u) (C : ℝ)
    (hC : ∀ n x, |Y.act (cut n) x| ≤ C) (n : ℕ) (x : Space d) :
    localFourth (Y.act u) n x ≤
      (18*(Y.act (Y.act u) x)^2 + 32*C^2*(Y.act u x)^2) +
      2 * (Y.act (probe (Y.act u) n) x + Y.act u x * probe (Y.act u) n x) := by
  have hz := Y.smooth hu
  unfold probe localFourth
  rw [Y.product ((smooth_cut n).pow 4) (hz.pow 3),Y.power (smooth_cut n),Y.power hz]
  norm_num
  exact quartic_arithmetic _ _ _ _ _ bump.nonneg bump.le_one (hC n x)

variable [IsProbabilityMeasure (law u)]

theorem square_memLp (hu : ContDiff ℝ ∞ u)
    (hz : MemLp (Y.act u) 2 (law u)) (hh : MemLp (Y.act (Y.act u)) 2 (law u)) :
    MemLp (fun x => Y.act u x ^ 2) 2 (law u) := by
  obtain ⟨C,hC⟩ := Y.cut_bound
  have hz' := Y.smooth hu
  have ht : ContDiff ℝ ∞ (fun x => Y.act u x ^ 2) := hz'.pow 2
  rw [memLp_two_iff_integrable_sq ht.continuous.aestronglyMeasurable]
  let b := fun x => 18*(Y.act (Y.act u) x)^2 + 32*C^2*(Y.act u x)^2
  have hib : Integrable b (law u) :=
    (((memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh).const_mul 18).add
      (((memLp_two_iff_integrable_sq hz.aestronglyMeasurable).mp hz).const_mul (32*C^2))
  have hg (n : ℕ) : Integrable (localFourth (Y.act u) n) (law u) := by
    apply Continuous.integrable_of_hasCompactSupport
    · unfold localFourth
      fun_prop
    · apply compact_at_cut (n := n)
      intro x hx
      simp [localFourth,hx]
  refine integrable_fatou (C := ∫ x, b x ∂law u) hg (fun n x => sq_nonneg _) ?_ ?_
    (ht.continuous.pow 2).aestronglyMeasurable
  · intro n
    let p := probe (Y.act u) n
    have hp : ContDiff ℝ ∞ p := ((smooth_cut n).pow 4).mul (hz'.pow 3)
    have hcp : HasCompactSupport p := probe_compact _ _
    have hp' := hp.continuous.integrable_of_hasCompactSupport (μ := law u) hcp
    have hcancel := Y.cancellation hu hp hp'
    have hc : Integrable (fun x => Y.act p x + Y.act u x*p x) (law u) :=
      ((Y.smooth hp).continuous.add (hz'.continuous.mul hp.continuous)).integrable_of_hasCompactSupport
        ((Y.compact hcp).add (hcp.mul_left (f := Y.act u)))
    have hzero := hcancel.integral hu hc
    have hle := integral_mono (hg n) (hib.add (hc.const_mul 2)) (Y.test_inequality hu C hC n)
    rw [integral_add' hib (hc.const_mul 2), integral_const_mul, hzero, mul_zero, add_zero] at hle
    exact hle
  · intro x
    simpa only [localFourth,one_pow,one_mul] using
      (((cut_limit x).pow 2).mul_const (Y.act u x ^ 2)).pow 2

theorem cubic_cancel (hu : ContDiff ℝ ∞ u)
    (hz : MemLp (Y.act u) 2 (law u)) (hh : MemLp (Y.act (Y.act u)) 2 (law u)) :
    Cancel u (fun x => 3*(Y.act (Y.act u) x * (Y.act u x)^2) + ((Y.act u x)^2)^2) := by
  have hz₂ := Y.square_memLp hu hz hh
  have hi : Integrable (fun x => (Y.act u x)^3) (law u) := by
    simpa only [pow_succ (Y.act u _) 2] using
      (show Integrable (fun x => (Y.act u x)^2 * Y.act u x) (law u) from hz₂.integrable_mul hz)
  apply (Y.cancellation hu ((Y.smooth hu).pow 3) hi).congr
  intro x
  rw [Y.power (Y.smooth hu)]
  norm_num
  ring

theorem fourth_identity (hu : ContDiff ℝ ∞ u)
    (hz : MemLp (Y.act u) 2 (law u)) (hh : MemLp (Y.act (Y.act u)) 2 (law u)) :
    3 * (∫ x, Y.act (Y.act u) x * (Y.act u x)^2 ∂law u) +
      (∫ x, ((Y.act u x)^2)^2 ∂law u) = 0 := by
  have hz₂ := Y.square_memLp hu hz hh
  have hi : Integrable (fun x => Y.act (Y.act u) x * (Y.act u x)^2) (law u) :=
    hh.integrable_mul hz₂
  have hj := (memLp_two_iff_integrable_sq hz₂.aestronglyMeasurable).mp hz₂
  have h := (Y.cubic_cancel hu hz hh).integral hu ((hi.const_mul 3).add hj)
  rwa [integral_add (hi.const_mul 3) hj, integral_const_mul] at h

theorem fourth_bound (hu : ContDiff ℝ ∞ u)
    (hz : MemLp (Y.act u) 2 (law u)) (hh : MemLp (Y.act (Y.act u)) 2 (law u)) :
    (∫ x, Y.act u x ^ 4 ∂law u) ≤ 9 * ∫ x, Y.act (Y.act u) x ^ 2 ∂law u := by
  have hz₂ := Y.square_memLp hu hz hh
  have hi : Integrable (fun x => Y.act (Y.act u) x * (Y.act u x)^2) (law u) :=
    hh.integrable_mul hz₂
  have hj := (memLp_two_iff_integrable_sq hz₂.aestronglyMeasurable).mp hz₂
  have hk := (memLp_two_iff_integrable_sq hh.aestronglyMeasurable).mp hh
  have h : 0 ≤ ∫ x, (((Y.act u x)^2)^2 +
      6 * (Y.act (Y.act u) x * (Y.act u x)^2) + 9 * (Y.act (Y.act u) x)^2) ∂law u := by
    apply integral_nonneg
    intro x
    dsimp only [Pi.zero_apply]
    linarith only [sq_nonneg ((Y.act u x)^2 + 3 * Y.act (Y.act u) x)]
  have hl : Integrable (fun x => ((Y.act u x)^2)^2 +
      6 * (Y.act (Y.act u) x * (Y.act u x)^2)) (law u) := hj.add (hi.const_mul 6)
  rw [integral_add hl (hk.const_mul _), integral_add hj (hi.const_mul _),
    integral_const_mul, integral_const_mul] at h
  have hid := Y.fourth_identity hu hz hh
  simp only [← pow_mul] at h hid
  linarith only [h,hid]

end Direction
end
end Landau.Velocity
