module
public import Sharp.ChordEnvelopes
public import Sharp.ChordGlobal
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}


namespace Chord

theorem rank_hot_bound (hd : 2 ≤ d) (hs : Standard μ) {e : Fin d}
    (he : diagonal μ e = d) (ht : 0 < t) :
    chordInfo μ 0 ((d:ℝ)/order d) t e ≤
      1/(relaxationRate d * t^2 * thermalFactor d t) := by
  have hδ : MinDiffusion μ 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  have hx : diffusivity μ e = 0 := by rw [diffusivity,he,sub_self,zero_div]
  have h := hottest_identity hd hδ hx ht
  have h₁ := div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 1-0) (angular_gap hd ht.le).1)
    (upper_pos hd ht).le
  have h₂ := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  have hh := relaxationRate_pos hd
  have hr := thermalFactor_pos d t
  refine le_trans ((le_div_iff₀ h₂).mpr ?_) (one_div_le_one_div_of_le (by positivity) ?_)
  · rw [mul_comm,h]
    exact sub_le_self _ h₁
  rw [band_expansion,zero_mul,add_zero]
  exact fisher_floor hd ht.le

theorem rank_cold_bound (hd : 2 ≤ d) (hs : Standard μ) {e : Fin d}
    (he : diagonal μ e = d) (ht : 0 < t) {i : Fin d} (hi : i ≠ e) :
    chordInfo μ 0 ((d:ℝ)/order d) t i ≤
      (2*order d+1)/(4*(d:ℝ)*t*thermalFactor d t) := by
  obtain ⟨_,he',hδ⟩ := rank_zero hd hs he hi
  have h := hottest_cold hd hs hδ he' ht hi
  have hq := order_pos hd
  have hd' : 0 < (d:ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hp := bandClock_pos_of_pos hd hδ.1 hδ.2.1 ht
  rw [band_expansion,zero_mul,add_zero] at h hp
  rw [div_self hp.ne',mul_one] at h
  have hr := thermalFactor_pos d t
  have hh : 0 < 2*((d:ℝ)/order d)*t*thermalFactor d t := by positivity
  refine le_trans ((le_div_iff₀ (upper_pos hd ht)).mpr
    ((mul_comm _ _).le.trans h)) ?_
  refine (div_le_div_of_nonneg_left (by
    linarith only [show (0:ℝ) ≤ 1/(2*order d) by positivity])
    hh (upper_floor hd ht.le)).trans_eq ?_
  field_simp
  ring

/-- A nonasymptotic estimate on the original law. The transverse
constant specializes to 3/8 in two dimensions before the heat factor. -/
theorem rank_tests (hv : MomentFlow ν) {e : Fin d}
    (he : diagonal (ν 0) e = d) (ht : 0 < t) :
    TestCap (ν t) e (1/(relaxationRate d * t^2 * thermalFactor d t)) ∧
    ∀ i, i ≠ e → TestCap (ν t) i ((2*order d+1)/(4*(d:ℝ)*t*thermalFactor d t)) := by
  have hd := hv.dim
  have : NeZero d := ⟨by omega⟩
  have hs := hv.normal 0 le_rfl
  have hδ : MinDiffusion (ν 0) 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd⟩
  obtain ⟨hβ,htop,hm⟩ := chord_top hd hs hδ
  have h := chord_measure_test hv rfl hδ hβ htop hm ht
  exact ⟨fun φ hφ hc => (h e φ hφ hc).trans (rank_hot_bound hd hs he ht),
    fun i hi φ hφ hc => (h i φ hφ hc).trans (rank_cold_bound hd hs he ht hi)⟩

#print axioms rank_tests

end Chord

end
end Landau.Sharp
