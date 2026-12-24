module

public import SemanticAudit.Spatial
public import Landau.UnboundedTests
public import Landau.Flux

@[expose] public section

/-! The kernel divergence and the removal of a common compact cutoff. -/

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000

open Landau.Velocity

variable {d : ℕ} {f : ℝ → V d → ℝ} {f₀ h k : V d → ℝ} {g : V d → V d}
  {s t m : ℝ}

namespace FluxCheck

theorem d_eq (i : Fin d) (h : V d → ℝ) : derivAt i h = D i h := by
  rw [partial_eq]
  rfl

theorem d_flip (i : Fin d) (v w : V d) (hs : ContDiff ℝ ∞ h) :
    D i (fun x => h (v-x)) w = -D i h (v-w) := by
  have he : HasFDerivAt (fun x : V d => v-x) (-ContinuousLinearMap.id ℝ (V d)) w := by
    simpa using (hasFDerivAt_id (𝕜 := ℝ) (x := w)).const_sub v
  unfold D
  rw [show (fun x => h (v-x)) = h ∘ (fun x => v-x) from rfl,
    ((hs.differentiable (by simp) _).hasFDerivAt.comp w he).fderiv,
    ContinuousLinearMap.comp_apply]
  exact map_neg _ _

theorem entry_smooth (i j : Fin d) : ContDiff ℝ ∞ (fun z : V d => a z i j) := by
  unfold a lengthSq
  fun_prop

theorem d_entry (v w : V d) (i j : Fin d) :
    derivAt j (fun x : V d => a (v-x) i j) w =
      (v i - w i) / ((d : ℝ)-1) - (if j = i then (v i - w i) / ((d : ℝ)-1) else 0) := by
  rw [d_eq, d_flip j v w (entry_smooth i j)]
  have he (x : V d) : a x i j =
      (r2 x * (if i = j then (1 : ℝ) else 0) - x i * x j) * ((d:ℝ)-1)⁻¹ := by
    simp only [a,lengthSq,r2,pow_two,div_eq_mul_inv]
  simp only [he]
  rw [D_mul _ _ (by fun_prop) contDiff_const, D_const, D_sub _ _ (by fun_prop) (by fun_prop),
    D_mul _ _ smooth_r2 contDiff_const, D_const,D_r2,
    D_mul _ _ (by fun_prop) (by fun_prop),D_coord,D_coord]
  by_cases hij : i = j
  · subst j
    simp only [ite_true,Pi.sub_apply]
    ring
  · simp only [hij,Ne.symm hij,ite_true,ite_false,Pi.sub_apply]
    ring

theorem div_kernel (hd : 2 ≤ d) (v w : V d) (i : Fin d) :
    ∑ j, derivAt j (fun x : V d => a (v-x) i j) w = v i - w i := by
  have hp : 0 < (d:ℝ)-1 := by
    have : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  simp only [d_entry,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  field_simp

theorem vanishes_C1 (hs : ContDiff ℝ 1 h) (hi : Integrable h) (i : Fin d) :
    Vanishes (derivAt i h) := by
  refine ⟨Spatial.d_cont hs i,?_⟩
  have ht := (X_cut_limit (.inl i) hi).neg
  rw [neg_zero] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  have hh : ContDiff ℝ 1 (cut (d := d) n) := (smooth_cut n).of_le (by simp)
  have he := Spatial.d_zero (φ := cut n * h) (hh.mul hs) ((cut_compact n).mul_right) i
  have hd := he.value
  simp only [Spatial.d_mul hh hs] at hd
  rw [integral_add (cut_integrable n (Spatial.d_cont hs i))] at hd
  · change -(∫ x, D i (cut n) x * h x) = _
    simp_rw [d_eq] at hd
    unfold truncated
    rw [d_eq]
    rw [add_eq_zero_iff_eq_neg] at hd
    simpa only [mul_comm (h _)] using hd.symm
  · rw [d_eq]
    exact (X_cut_times_integrable (.inl i) n hi).congr
      (ae_of_all _ fun x => mul_comm (D i (cut n) x) (h x))

end FluxCheck

end
end Article
