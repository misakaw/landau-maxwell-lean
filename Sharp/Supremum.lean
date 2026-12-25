module
public import Sharp.MassCost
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


open Landau.Paper.TwoBeamAudit

/-- Transfer an arbitrary uniform constant proved for flows in a
principal frame, without changing the original class or the value of
the constant. -/
theorem unframe_bound {C : ℝ}
    (h : ∀ ξ : Curve d, MomentFlow ξ → ∀ t, 0 < t → ScaledD ξ t ≤ C)
    (hw : Weak ν) (hn : Normalized (ν 0)) (ht : 0 < t) :
    ScaledD ν t ≤ C := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hm := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ht).2]
  exact h _ hm t ht

theorem supremum_bound {C : ℝ} (hd : 2 ≤ d) (hC : 0 ≤ C)
    (h : ∀ ξ : Curve d, MomentFlow ξ → ∀ t, 0 < t → ScaledD ξ t ≤ C) :
    Twin.bestConstant d ≤ C := by
  have hex : allTimes d ≤ ENNReal.ofReal C := by
    refine iSup_le fun t => iSup_le fun ht => ?_
    unfold atTime
    rw [ENNReal.mul_iSup]
    refine iSup_le fun f => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hf => ?_
    have h₀ := (same_class hd).mp hf
    have hg := h₀.datum
    let g := JQHL.positivePart f
    have hn : Normalized (densityPath g 0) := by
      refine ⟨hg.weakEq.second _ le_rfl, ⟨?_⟩, hg.centered, hg.trace⟩
      exact (ENNReal.toReal_eq_one_iff _).mp hg.unit
    have hu := unframe_bound h hg.weakEq hn ht
    have he : canonicalDensity (densityPath g t) =ᵐ[volume] f t :=
      ((hg.slices t ht.le).canonical_ae rfl).trans (h₀.slices t ht.le).ae
    rw [← ENNReal.toReal_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (finite_split hd hf ht).1) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hC,
      ← value_eq hd hf ht,value,scale_ratio,(finite_split hd hf ht).2.2,
      Paper.production_eq (hf.1.slices t ht.le),← closedD_congr he]
    exact hu
  rw [same_constant hd] at hex
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hex

/-- Both implications are stated for every real candidate constant. -/
theorem supremum_iff {C : ℝ} (hd : 2 ≤ d) :
    Twin.bestConstant d ≤ C ↔
      ∀ ξ : Curve d, MomentFlow ξ → ∀ t, 0 < t → ScaledD ξ t ≤ C := by
  constructor
  · intro h ξ hv τ ht
    have hsup := standard_le_sup hv (static_estimate hd)
      (fun n => hv.smoothDatum (rescaling_reg n)) ht
    have hb : BddAbove (scaledSupremum d '' Ioi (0:ℝ)) := by
      refine ⟨Improved.bound d,?_⟩
      rintro _ ⟨r,hr,rfl⟩
      exact Improved.all_times hd hr
    have hc : scaledSupremum d τ ≤ Twin.bestConstant d := le_csSup hb ⟨τ,ht,rfl⟩
    exact le_trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (fixed_time_bounds (static_estimate hd) hd ht).1 hsup)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith)))) (hc.trans h)
  intro h
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨ν,hv,_⟩ := (Atom.Beams.standard i).existence hd
  have hp : 0 < Real.exp (2*1)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  exact supremum_bound hd ((mul_nonneg hp.le ENNReal.toReal_nonneg).trans
    (h ν hv 1 zero_lt_one)) h

#print axioms unframe_bound
#print axioms supremum_bound
#print axioms supremum_iff

end
end Landau.Sharp
