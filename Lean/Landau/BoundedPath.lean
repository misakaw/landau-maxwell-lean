module

public import Landau.Subsolution

@[expose] public section

/-! A direct L² uniqueness argument for bounded probability densities. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {U V R : Path d} {M N : ℝ → Fin d → ℝ} {t b r s : ℝ}

structure BoundedPath (U : Path d) : Prop where
  joint : Joint (Ici 0) U
  nonneg : ∀ t, 0 ≤ t → ∀ x, 0 ≤ U t x
  mean : ∀ t, 0 ≤ t → Mean volume 1 (U t)
  bounded : ∃ K : ℝ, ∀ t, 0 ≤ t → ∀ x, U t x ≤ K

def difference (U V : Path d) : Path d := fun t x => U t x - V t x

theorem window_subset (b : ℝ) :
    window (d := d) 0 b ⊆ Ici (0:ℝ) ×ˢ univ := prod_mono (fun _ ht => ht.1) Subset.rfl

theorem BoundedPath.integrable (hu : BoundedPath U) (b : ℝ) :
    Integrable (uncurried U) (slab 0 b) := by
  have hi : AEStronglyMeasurable (uncurried U) (slab 0 b) :=
    window_measurable (hu.joint.cont.mono (window_subset b))
  apply (integrable_prod_iff hi).mpr
  constructor
  · exact (ae_restrict_mem measurableSet_Icc).mono fun t ht => (hu.mean t ht.1).integrable
  · refine (integrable_const (1:ℝ)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simp only [uncurried,Real.norm_eq_abs,abs_of_nonneg (hu.nonneg t ht.1 _)]
    exact (hu.mean t ht.1).value.symm

theorem BoundedPath.damped_bound (hu : BoundedPath U) (hv : BoundedPath V) :
    ∃ K : ℝ, ∀ u, 0 ≤ u → ∀ x,
      ‖damped (difference U V) u x‖ ≤ (U u x + V u x) * K := by
  obtain ⟨C,hc⟩ := hu.bounded
  obtain ⟨D,hd⟩ := hv.bounded
  refine ⟨C+D,fun u h x => ?_⟩
  have h₁ := hu.nonneg u h x
  have h₂ := hv.nonneg u h x
  have he : attenuate d u ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) h)
  rw [Real.norm_eq_abs,abs_of_nonneg (damped_nonneg _ _ _)]
  refine (mul_le_of_le_one_left (mul_self_nonneg _) he).trans ?_
  have hi := mul_le_mul_of_nonneg_left (add_le_add (hc u h x) (hd u h x)) (add_nonneg h₁ h₂)
  unfold difference
  nlinarith only [hi,mul_nonneg h₁ h₂]

theorem BoundedPath.damped_integrable (hu : BoundedPath U) (hv : BoundedPath V) (ht : 0 ≤ t) :
    Integrable (damped (difference U V) t) := by
  obtain ⟨K,hk⟩ := hu.damped_bound hv
  exact (((hu.mean t ht).integrable.add (hv.mean t ht).integrable).mul_const K).mono'
    (((hu.joint.sub hv.joint).damped_joint.smooth _ ht).continuous.aestronglyMeasurable)
    (ae_of_all _ (hk t ht))

theorem BoundedPath.damped_slab (hu : BoundedPath U) (hv : BoundedPath V) (b : ℝ) :
    Integrable (uncurried (damped (difference U V))) (slab 0 b) := by
  obtain ⟨K,hk⟩ := hu.damped_bound hv
  exact (((hu.integrable b).add (hv.integrable b)).mul_const K).mono'
    (window_measurable ((hu.joint.sub hv.joint).damped_joint.cont.mono (window_subset b)))
    (ae_window.mono fun z hz => hk _ hz.1.1 z.2)

def Evolves (M : ℝ → Fin d → ℝ) (U : Path d) :=
  ∀ x t, 0 < t → HasDerivAt (fun u => U u x) (generator (fieldWeights M t) (U t) x) t

theorem Evolves.sub (hu : Evolves M U) (hv : Evolves M V)
    (hu' : Joint (Ici 0) U) (hv' : Joint (Ici 0) V) :
    Evolves M (difference U V) := by
  intro x t ht
  unfold difference
  rw [generator_subtract _ _ (hu'.smooth t ht.le) (hv'.smooth t ht.le)]
  exact (hu x t ht).sub (hv x t ht)

theorem BoundedPath.unique (hu : BoundedPath U) (hv : BoundedPath V)
    (hd : 2 ≤ d) (hc : ∀ i, ContinuousOn (fun u => M u i) (Ici 0))
    (hm : ∀ t, 0 ≤ t → Allowed (M t))
    (hu' : Evolves M U) (hv' : Evolves M V) (h₀ : U 0 = V 0) (ht : 0 ≤ t) :
    U t = V t := by
  let W := difference U V
  have hw : Joint (Ici 0) W := hu.joint.sub hv.joint
  have hw' : Evolves M W := hu'.sub hv' hu.joint hv.joint
  have hh : Coefficients M 0 t :=
    ⟨fun i => (hc i).mono (fun _ ha => ha.1),
      fun a ha => (hm a ha.1).nonneg,fun a ha => (hm a ha.1).trace⟩
  have hi := hu.damped_integrable hv ht
  have he := subsolution_mass ht hh hc hw.damped_joint (hw.rate_joint hc)
    (fun x a ha => damped_derivative x (hw' x a ha))
    (fun a ha => damped_subsolution hw hd ha (hm a ha))
    (hu.damped_slab hv t) (hu.damped_integrable hv le_rfl) hi
  have hz : damped W 0 = 0 := by
    funext x
    simp only [damped,W,difference,h₀,sub_self,mul_zero,Pi.zero_apply]
  simp only [hz,Pi.zero_apply,integral_zero] at he
  have hn : 0 ≤ damped W t := damped_nonneg _ _
  have ha := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm he (integral_nonneg hn))
  have he' := (Continuous.ae_eq_iff_eq volume
    (hw.damped_joint.smooth t ht).continuous continuous_zero).mp ha
  funext x
  have hx : attenuate d t * (W t x * W t x) = 0 := congrFun he' x
  have hp : 0 < attenuate d t := Real.exp_pos _
  exact sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hp.ne'))

end
end Landau.Velocity
