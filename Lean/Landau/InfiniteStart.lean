module

public import Landau.Paper
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

/-! A genuine test of the infinite branch of (3a).
A uniform density on a bounded open set with null boundary cannot
have finite production. In particular every dimension admits such a
solution at every positive mass. -/

namespace Landau.Paper
open MeasureTheory Set Metric Filter
open scoped ENNReal ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {d : ℕ} {U : Set (V d)} {ρ : V d → ℝ} {g : V d → V d} {c m : ℝ}

theorem RootGradient.constant_on (hg : RootGradient ρ g) (ho : IsOpen U)
    (he : ∀ v ∈ U, ρ v = c) (i : Fin d) :
    ∀ᵐ v ∂volume, v ∈ U → g v i = 0 := by
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hg.1 i).locallyIntegrableOn U)
  intro φ hφ hc hs
  simp only [smul_eq_mul,mul_comm (φ _)]
  rw [hg.2 i φ hφ hc]
  have hφ' : (fun v => Real.sqrt (ρ v) * partialD i φ v) =
      (fun v => Real.sqrt c * Velocity.D i φ v) := by
    funext v
    by_cases hv : v ∈ U
    · rw [he _ hv]
      rfl
    have hz := fderiv_of_notMem_tsupport ℝ (mt (@hs v) hv)
    simp [partialD,Velocity.D,hz]
  rw [hφ',← (Velocity.smooth_weak_gradient (u := fun _ : V d => Real.sqrt c)
    contDiff_const).parts i φ hφ hc]
  simp only [Velocity.gradientOf,Velocity.D_const,zero_mul,integral_zero]

theorem no_flat_gradient (hd : 2 ≤ d) (h : Admissible ρ) (hm : 0 < ∫ v, ρ v)
    (hg : RootGradient ρ g) (hz : ∀ i, ∀ᵐ v ∂volume, g v i = 0) : False := by
  have hzero : Velocity.WeakGradient (Velocity.sqrtDensity ρ) 0 :=
    ((gradient_iff _ _).mp hg).congr .rfl hz
  have hF : fisher ρ = 0 := by
    rw [fisher_eq h,hzero.closedF_eq]
    simp [Velocity.gradientCost,Velocity.tensorForm]
  have hp : 0 < ENNReal.ofReal (d * (∫ v, ρ v)^2) := by
    have : 0 < d := by omega
    exact ENNReal.ofReal_pos.mpr (by positivity)
  have hu := energy_split hd h
  rw [hF] at hu
  exact hp.ne' (add_eq_zero.mp hu.symm).2

theorem indicator_no_gradient (hd : 2 ≤ d) (h : Admissible ρ) (hm : 0 < ∫ v, ρ v)
    (ho : IsOpen U) (hn : volume (frontier U) = 0)
    (he : ρ = U.indicator (fun _ => c)) : ¬∃ g, RootGradient ρ g := by
  rintro ⟨g,hg⟩
  apply no_flat_gradient hd h hm hg
  intro i
  have hi := hg.constant_on ho (c := c) (fun v hv => by rw [he,indicator_of_mem hv]) i
  have hu := hg.constant_on isClosed_closure.isOpen_compl (U := (closure U)ᶜ) (c := 0)
    (fun v hv => by rw [he,indicator_of_notMem (fun hv' => hv (subset_closure hv'))]) i
  have hs : ∀ᵐ v ∂volume, v ∉ frontier U := by simpa only [ae_iff,not_not] using! hn
  filter_upwards [hi,hu,hs] with v hv hw hs
  by_cases hm : v ∈ U
  · exact hv hm
  exact hw (fun hh => hs ⟨hh,by rwa [ho.interior_eq]⟩)

theorem production_infinite (hd : 2 ≤ d) (h : Admissible ρ)
    (hn : ¬∃ g, RootGradient ρ g) : production ρ = ⊤ := by
  have hg : ¬∃ g, Velocity.WeakGradient (Velocity.sqrtDensity ρ) g :=
    fun ⟨g,hg⟩ => hn ⟨g,(gradient_iff _ _).mpr hg⟩
  have hu := energy_split hd h
  rw [fisher_eq h,Velocity.closedF_of_no_gradient hg] at hu
  by_contra hfin
  exact ENNReal.add_ne_top.mpr ⟨hfin,ENNReal.ofReal_ne_top⟩ hu.symm

/-- Here V has the sup norm, so the open unit ball is the open cube
(-1,1)^d. The normalization uses its actual Lebesgue volume. -/
def uniformCube (d : ℕ) (m : ℝ) : V d → ℝ :=
  let B := ball (0 : V d) 1
  B.indicator (fun _ => m / volume.real B)

theorem cube_start (hd : 2 ≤ d) (hm : 0 < m) :
    Admissible (uniformCube d m) ∧ (∫ v, uniformCube d m v) = m ∧
      (¬∃ g, RootGradient (uniformCube d m) g) ∧ production (uniformCube d m) = ⊤ := by
  let B := ball (0 : V d) 1
  let c := m / volume.real B
  have hV : 0 < volume.real B :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : V d) zero_lt_one).ne' measure_ball_lt_top.ne
  have hc : 0 < c := div_pos hm hV
  have ho : IsOpen B := isOpen_ball
  have hi (u : V d → ℝ) (hu : Continuous u) : Integrable (B.indicator u) := by
    rw [integrable_indicator_iff ho.measurableSet]
    exact (hu.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set ball_subset_closedBall
  have ha : Admissible (uniformCube d m) := by
    refine ⟨ae_of_all _ (fun v => ?_),hi (fun _ => c) continuous_const,?_⟩
    · change 0 ≤ B.indicator (fun _ => c) v
      exact indicator_nonneg (fun _ _ => hc.le) _
    · have he : (fun v => uniformCube d m v * radiusSq v) = B.indicator
          (fun v => c * radiusSq v) := by
        funext v
        change B.indicator (fun _ => c) v * _ = _
        by_cases hv : v ∈ B <;> simp [hv]
      rw [he]
      exact hi _ (by unfold radiusSq; fun_prop)
  have he : (∫ v, uniformCube d m v) = m := by
    change (∫ v, B.indicator (fun _ => c) v) = m
    rw [integral_indicator_const _ ho.measurableSet,smul_eq_mul]
    exact mul_div_cancel₀ m hV.ne'
  have hn : volume (frontier B) = 0 :=
    measure_mono_null frontier_ball_subset_sphere
      (Measure.addHaar_sphere_of_ne_zero volume 0 one_ne_zero)
  have hg := indicator_no_gradient hd ha (he.symm ▸ hm) ho hn (c := c) rfl
  exact ⟨ha,he,hg,production_infinite hd ha hg⟩

/-- The infinite branch in (3a) is attained at time zero in a nonempty
class of solutions, and it yields the claimed bound at every t > 0. -/
theorem infinite_start (hd : 2 ≤ d) (hm : 0 < m) :
    ∃ f : ℝ → V d → ℝ, Solution f (uniformCube d m) ∧ (∫ v, f 0 v) = m ∧
      production (f 0) = ⊤ ∧ ∀ t, 0 < t →
      production (f t) ≠ ⊤ ∧ scaled m (f t) ≤
        ENNReal.ofReal (128*d / (Real.exp (2*m*t)-1)) := by
  obtain ⟨ha,he,_,htop⟩ := cube_start hd hm
  obtain ⟨f,hf,_⟩ := well_posed hd ha (he.symm ▸ hm)
  refine ⟨f,hf,(integral_congr_ae hf.initial).trans he,?_,?_⟩
  · rw [production_eq (hf.slices _ le_rfl),Velocity.closedD_congr hf.initial,
      ← production_eq ha,htop]
  · intro t ht
    have h := comparison hd hf hm he le_rfl ht
    exact ⟨positive_time hd hf hm he ht,by simpa only [sub_zero] using h.1.trans h.2⟩

end
end Landau.Paper
