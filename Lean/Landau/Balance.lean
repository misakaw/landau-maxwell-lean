module

public import Landau.Boundary

@[expose] public section

/-!
# From a local balance to a global, absolutely integrable loss

We do not assume integrability of the loss. The compactly supported
identities first give a finite limit for its truncated integrals.
Fatou's lemma then proves integrability on the whole slab.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {a b q : ℝ} {M : ℝ → Fin d → ℝ} {E R B Z : Phase d → ℝ}

structure Transport (M : ℝ → Fin d → ℝ) (q : ℝ) (E R B Z : Phase d → ℝ) (a b : ℝ) :
    Prop where
  coeff : Coefficients M a b
  e_cont : ContinuousOn E (window a b)
  r_cont : ContinuousOn R (window a b)
  b_cont : ContinuousOn B (window a b)
  z_cont : ContinuousOn Z (window a b)
  e_smooth : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (fun x => E (t,x))
  e_deriv : ∀ x t, t ∈ Ioo a b → HasDerivAt (fun r => E (r,x)) (R (t,x)) t
  identity : ∀ t ∈ Icc a b, ∀ x,
    R (t,x) = generator (weights (M t) q) (fun y => E (t,y)) x + B (t,x) - Z (t,x)
  z_pos : ∀ z, 0 ≤ Z z
  e_slice : ∀ t ∈ Icc a b, Integrable (fun x => E (t,x))
  e_int : Integrable E (slab a b)
  b_int : Integrable B (slab a b)

theorem slab_mono_right {s : ℝ} (hs : s ≤ b) :
    slab (d := d) a s ≤ slab a b := by
  unfold slab
  rw [Measure.restrict_prod_eq_prod_univ,Measure.restrict_prod_eq_prod_univ]
  exact Measure.restrict_mono (prod_mono (Icc_subset_Icc_right hs) Subset.rfl) le_rfl

namespace Transport

variable (h : Transport M q E R B Z a b)
include h

theorem restrict_right {s : ℝ} (hs : s ≤ b) : Transport M q E R B Z a s := by
  have hw : window (d := d) a s ⊆ window a b :=
    prod_mono (Icc_subset_Icc_right hs) Subset.rfl
  exact ⟨h.coeff.restrict_right hs,h.e_cont.mono hw,h.r_cont.mono hw,h.b_cont.mono hw,
    h.z_cont.mono hw,fun t ht => h.e_smooth t (Icc_subset_Icc_right hs ht),
    fun x t ht => h.e_deriv x t (Ioo_subset_Ioo_right hs ht),
    fun t ht => h.identity t (Icc_subset_Icc_right hs ht),h.z_pos,
    fun t ht => h.e_slice t (Icc_subset_Icc_right hs ht),
    h.e_int.mono_measure (slab_mono_right hs),h.b_int.mono_measure (slab_mono_right hs)⟩

theorem cut_balance (hab : a ≤ b) (n : ℕ) :
    (∫ z, localize n Z z ∂slab a b) =
      truncated (fun x => E (a,x)) n + (∫ z, localize n B z ∂slab a b) +
      (∫ z, boundary M E n z ∂slab a b) - truncated (fun x => E (b,x)) n := by
  let H : Phase d → ℝ := fun z => R z - B z + Z z
  have hc : ContinuousOn H (window a b) := (h.r_cont.sub h.b_cont).add h.z_cont
  have hs := slice_mean_gen (q := q) n h.coeff h.e_int h.e_smooth hc
    (fun t ht x => by unfold H; rw [h.identity t ht x]; ring)
  have he : localize n H = (localize n R - localize n B) + localize n Z := by
    ext z
    simp only [H,localize,Pi.add_apply,Pi.sub_apply,mul_add,mul_sub]
  have ir := localized_integrable n h.r_cont
  have ib := localized_integrable n h.b_cont
  have iz := localized_integrable n h.z_cont
  rw [he,integral_add' (ir.sub ib) iz,integral_sub' ir ib,
    local_time_integral n hab h.e_cont h.r_cont h.e_deriv] at hs
  linarith

theorem loss_limit (hab : a ≤ b) :
    Tendsto (fun n => ∫ z, localize n Z z ∂slab a b) atTop
      (𝓝 ((∫ x, E (a,x)) + (∫ z, B z ∂slab a b) - ∫ x, E (b,x))) := by
  have ha := truncated_tendsto (h.e_slice a (left_mem_Icc.mpr hab))
  have hb := truncated_tendsto (h.e_slice b (right_mem_Icc.mpr hab))
  have hl := ((ha.add (localized_converges h.b_int)).add
    (h.coeff.boundary_limit h.e_int)).sub hb
  rw [add_zero] at hl
  exact hl.congr' (Eventually.of_forall fun n => (h.cut_balance hab n).symm)

theorem loss_integrable (hab : a ≤ b) : Integrable Z (slab a b) := by
  obtain ⟨C,hC⟩ := (h.loss_limit hab).bddAbove_range
  refine integrable_fatou (C := C) (fun n => localized_integrable n h.z_cont)
    (fun n z => mul_nonneg bump.nonneg (h.z_pos z)) (fun n => hC (mem_range_self n))
    (fun z => ?_) (window_measurable h.z_cont)
  simpa [localize] using (cut_limit z.2).mul_const (Z z)

theorem global_balance (hab : a ≤ b) :
    (∫ x, E (b,x)) - (∫ x, E (a,x)) = ∫ z, B z - Z z ∂slab a b := by
  have hi := h.loss_integrable hab
  have hs := tendsto_nhds_unique (h.loss_limit hab) (localized_converges hi)
  rw [integral_sub h.b_int hi]
  linarith

theorem balance_time (hab : a ≤ b) :
    (∫ x, E (b,x)) - (∫ x, E (a,x)) = ∫ t in Icc a b, ∫ x, B (t,x) - Z (t,x) := by
  rw [h.global_balance hab]
  exact integral_prod (fun z => B z - Z z) (h.b_int.sub (h.loss_integrable hab))

end Transport
end
end Landau.Velocity
