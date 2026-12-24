module

public import Landau.UnboundedTests
public import Landau.ImageDensity

@[expose] public section

/-!
# Rigidity for a zero distributional gradient

Translate compact smooth tests. The derivative of each pairing vanishes.
Use Fubini only after passing to a measurable representative, so that the
null set for a fixed translation need not be uniform in the translation.
-/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {u : Space d → ℝ}

def translation (z : Space d) : Similarity d where
  L := ContinuousLinearEquiv.refl ℝ _
  offset := z
  factor := 1
  pos := one_pos
  dot _ _ := (one_mul _).symm

theorem WeakGradient.zero_translate_coordinate (h : WeakGradient u 0)
    (hu : LocallyIntegrable u volume) (i : Fin d) (t : ℝ) :
    (fun x => u (x + t • e i)) =ᵐ[volume] u := by
  refine ae_eq_of_integral_contDiff_smul_eq ((translation (t • e i)).locally_comp hu) hu ?_
  intro φ hφ hc
  let F (s : ℝ) := ∫ x, u x * shiftedTest i φ s x
  have hd (s : ℝ) : HasDerivAt F 0 s := by
    have he := h.parts i _ (shiftedTest.smooth i hφ s) (shiftedTest.compact i hc s)
    simp only [Pi.zero_apply,zero_mul,integral_zero,shiftedTest.D_eq i hφ] at he
    exact he.symm ▸ shiftedTest.integral_diff i hu hφ hc s
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  change (∫ x, φ x * u (x + t • e i)) = ∫ x, φ x * u x
  unfold F at he
  rw [← integral_add_right_eq_self (fun x => u x * shiftedTest i φ t x) (t • e i)] at he
  simp only [shiftedTest,add_sub_cancel_right,zero_smul,sub_zero] at he
  simp_rw [mul_comm (φ _)]
  exact he

theorem WeakGradient.zero_translate (h : WeakGradient u 0)
    (hu : LocallyIntegrable u volume) (z : Space d) :
    (fun x => u (x + z)) =ᵐ[volume] u := by
  suffices ∀ S : Finset (Fin d), (fun x => u (x + ∑ i ∈ S, z i • e i)) =ᵐ[volume] u by
    simpa only [expand_e] using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ht := measurePreserving_add_right volume (z a • e a)
    have he := ht.quasiMeasurePreserving.ae_eq_comp ih
    simp only [Finset.sum_insert ha,← add_assoc]
    exact he.trans (h.zero_translate_coordinate hu a (z a))

theorem WeakGradient.zero_constant (h : WeakGradient u 0)
    (hu : LocallyIntegrable u volume) : ∃ c : ℝ, u =ᵐ[volume] fun _ => c := by
  let f := hu.aestronglyMeasurable.mk u
  have hm : Measurable f := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : u =ᵐ[volume] f := hu.aestronglyMeasurable.ae_eq_mk
  have hk (z : Space d) : ∀ᵐ x, f (x+z) = f x :=
    ((measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp he.symm).trans
      ((h.zero_translate hu z).trans he)
  have hall : ∀ᵐ x : Space d, ∀ᵐ z, f (x+z) = f x := by
    apply (Measure.ae_ae_comm (p := fun z x : Space d => f (x+z) = f x)
      (measurableSet_eq_fun (hm.comp (measurable_snd.add measurable_fst))
        (hm.comp measurable_snd))).mp
    exact ae_of_all _ hk
  obtain ⟨x,hx⟩ := hall.exists
  refine ⟨f x,he.trans ?_⟩
  have hh := (measurePreserving_sub_right volume x).quasiMeasurePreserving.ae hx
  filter_upwards [hh] with y hy
  simpa only [add_sub_cancel] using hy

end
end Landau.Velocity
