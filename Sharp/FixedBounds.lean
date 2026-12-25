module
public import Sharp.SmallLate
public import Sharp.Fading
public import Sharp.PersistentExcess
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


/-- The precise fixed-time supremum, with no restriction on the
initial covariance or on the initial value of the entropy production. -/
theorem fixed_bound_iff {C : ℝ} (hd : 2 ≤ d) (ht : 0 < t) :
    scaledSupremum d t ≤ C ↔
      ∀ ξ : Curve d, Weak ξ → Normalized (ξ 0) → ScaledD ξ t ≤ C := by
  constructor
  · intro h ξ hw hn
    obtain ⟨P,_,hp,hP⟩ := hn.axes
    have hm := P.standard_path zero_lt_one hw hP
    have hsup := standard_le_sup hm (static_estimate hd)
      (fun n => hm.smoothDatum (rescaling_reg n)) ht
    rw [ScaledD,← (hw.frame_at (static_estimate hd) hn hp ht).2]
    exact le_trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (fixed_time_bounds (static_estimate hd) hd ht).1 hsup)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith)))) h
  intro h
  have hp : 0 < Real.exp (2*t)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  have hh (f : ℝ → Space d → ℝ) (hf : JQHL.SmoothInitial f) :
      (Real.exp (2*t)-1)*(closedD (f t)).toReal ≤ C := by
    have hg := hf.datum
    let g := JQHL.positivePart f
    have hn : Normalized (densityPath g 0) := by
      refine ⟨hg.weakEq.second _ le_rfl, ⟨?_⟩, hg.centered, hg.trace⟩
      exact (ENNReal.toReal_eq_one_iff _).mp hg.unit
    have he : canonicalDensity (densityPath g t) =ᵐ[volume] f t :=
      ((hg.slices t ht.le).canonical_ae rfl).trans (hf.slices t ht.le).ae
    rw [← closedD_congr he]
    exact h _ hg.weakEq hn
  have hC : 0 ≤ C := by
    let i : Fin d := ⟨0,by omega⟩
    obtain ⟨ζ,hζ,_⟩ := (Atom.Beams.standard i).existence hd
    exact (mul_nonneg hp.le ENNReal.toReal_nonneg).trans
      (h _ hζ.toNormalizedWeak.toWeak (hζ.normal 0 le_rfl).normalized)
  have hu : JQHL.supremum d t ≤ ENNReal.ofReal (C/(Real.exp (2*t)-1)) := by
    refine iSup_le fun f => iSup_le fun hf => ?_
    have hfin : closedD (f t) ≠ ⊤ := ne_top_of_le_ne_top
      (fixed_time_bounds (static_estimate hd) hd ht).1
      (le_iSup_of_le f (le_iSup_of_le hf le_rfl))
    rw [← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hp).mpr (by rw [mul_comm]; exact hh f hf))
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
  rw [ENNReal.toReal_ofReal (by positivity),le_div_iff₀ hp,mul_comm] at hle
  exact hle

theorem fixed_fading (hd : 2 ≤ d) (ht : 0 < t) :
    scaledSupremum d t ≤ fadingBound d t :=
  (fixed_bound_iff hd ht).mpr (fun _ hw hn => fading_weak hw hn ht)

theorem fixed_plane (ht : 0 < t) (hs : 7/12 ≤ scale t) : scaledSupremum 2 t ≤ 3 :=
  (fixed_bound_iff le_rfl ht).mpr (fun _ hw hn => plane_cap hw hn ht hs)

theorem fixed_space (ht : 0 < t) (hs : 7/8 ≤ scale t) : scaledSupremum 3 t ≤ 4 :=
  (fixed_bound_iff (by norm_num) ht).mpr (fun _ hw hn => space_cap hw hn ht hs)

#print axioms fixed_bound_iff
#print axioms fixed_fading
#print axioms fixed_plane
#print axioms fixed_space

end
end Landau.Sharp
