module

public import Landau.WalkTight

@[expose] public section

/-! The time grids and passage of second moment bounds to a weak limit. -/

namespace Landau.Velocity.Walk
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000


variable {d : ℕ} {C H s t δ : ℝ}

theorem moment_closed {P : ℕ → ProbabilityMeasure (Space d)} {ν : ProbabilityMeasure (Space d)}
    (ht : Tendsto P refineNat (𝓝 ν)) (hm : ∀ᶠ n in refineNat, P n ∈ momentSet d C) :
    ν ∈ momentSet d C := by
  let G (k : ℕ) (x : Space d) := cut k x * weight x
  let m : Measure (Space d) := ν
  have hg (k : ℕ) : Continuous (G k) := (smooth_cut k).continuous.mul weight_cont
  have hc (k : ℕ) : HasCompactSupport (G k) := (cut_compact k).mul_right
  have hn (k : ℕ) (x : Space d) : 0 ≤ G k x :=
    mul_nonneg bump.nonneg (weight_pos _).le
  have hb (k : ℕ) : (∫ x, G k x ∂m) ≤ C := by
    refine le_of_tendsto (compact_pair_limit ht (hg k) (hc k)) ?_
    filter_upwards [hm] with n h
    exact (integral_mono ((hg k).integrable_of_hasCompactSupport (hc k)) h.1 (fun x =>
      mul_le_of_le_one_left (weight_pos _).le bump.le_one)).trans h.2
  have hp : 0 ≤ C := (integral_nonneg (hn 0) (μ := m)).trans (hb 0)
  have hh (k : ℕ) : (∫⁻ x, ENNReal.ofReal (G k x) ∂m) ≤ ENNReal.ofReal C := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hg k).integrable_of_hasCompactSupport (hc k))
      (ae_of_all _ (hn k))]
    exact ENNReal.ofReal_le_ofReal (hb k)
  have he : (∫⁻ x, ENNReal.ofReal (weight x) ∂m) ≤ ENNReal.ofReal C := by
    have ht' := lintegral_liminf_le (μ := m) (u := atTop) (f := fun k x => ENNReal.ofReal (G k x))
      (fun k => (hg k).measurable.ennreal_ofReal)
    refine le_trans ?_ (ht'.trans (liminf_le_of_frequently_le
      (Eventually.of_forall hh).frequently))
    apply le_of_eq
    refine lintegral_congr_ae (ae_of_all _ fun x => ?_)
    have hv : Tendsto (fun k => G k x) atTop (𝓝 (weight x)) := by
      simpa only [one_mul] using! (cut_limit x).mul_const (weight x)
    exact (ENNReal.tendsto_ofReal hv).liminf_eq.symm
  have h₀ : 0 ≤ᵐ[m] (weight (d := d)) := ae_of_all _ fun x => (weight_pos x).le
  have hv := weight_cont.aestronglyMeasurable (μ := m)
  refine ⟨⟨hv,(hasFiniteIntegral_iff_ofReal h₀).mpr (he.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  change (∫ x, weight x ∂m) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hv]
  exact ENNReal.toReal_le_of_le_ofReal hp he

def grid (δ t : ℝ) := ⌊t/δ⌋₊
def mesh (H : ℝ) (n : ℕ) := H*scale n

theorem grid_mono (hδ : 0 < δ) (hst : s ≤ t) : grid δ s ≤ grid δ t :=
  Nat.floor_mono (div_le_div_of_nonneg_right hst hδ.le)

theorem grid_lower (hδ : 0 < δ) (ht : 0 ≤ t) : grid δ t * δ ≤ t :=
  (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg ht hδ.le))

theorem grid_upper (hδ : 0 < δ) (t : ℝ) : t < grid δ t * δ + δ := by
  have hh := (div_lt_iff₀ hδ).mp (Nat.lt_floor_add_one (t/δ))
  rwa [add_mul,one_mul] at hh

theorem mesh_pos (hh : 0 < H) (n : ℕ) : 0 < mesh H n := mul_pos hh (scale_pos n)

theorem mesh_limit (H : ℝ) : Tendsto (mesh H) refineNat (𝓝 0) := by
  simpa only [mul_zero] using! (scale_tendsto.const_mul H).mono_left refine_le

theorem mesh_right (hh : 0 < H) : Tendsto (mesh H) refineNat (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (mesh_limit H)
    (.of_forall (mesh_pos hh))

theorem grid_end (hh : 0 < H) (n : ℕ) : grid (mesh H n) H = n+1 := by
  have he : H / mesh H n = ((n+1:ℕ):ℝ) := by
    simp only [mesh,scale,Nat.cast_add,Nat.cast_one]
    field_simp
  rw [grid,he,Nat.floor_natCast]

theorem grid_limit (hh : 0 < H) (ht : 0 ≤ t) :
    Tendsto (fun n => grid (mesh H n) t * mesh H n) refineNat (𝓝 t) := by
  have hl := (tendsto_const_nhds (x := t)).sub (mesh_limit H)
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => (sub_lt_iff_lt_add.mpr (grid_upper (mesh_pos hh n) t)).le)
    (fun n => grid_lower (mesh_pos hh n) ht)

end
end Landau.Velocity.Walk
