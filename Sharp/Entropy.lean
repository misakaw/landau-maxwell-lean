module

public import Sharp.Fisher
public import Landau.AtomicResult

@[expose] public section
namespace Landau.Sharp
open MeasureTheory Filter Topology Set Landau.Velocity Landau.Paper.TwoBeamAudit
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

/-- This bound quantifies over weak measure solutions, including singular starts. -/
def MeasureCap (d : ℕ) : Prop :=
  ∀ ν : Curve d, Weak ν → Normalized (ν 0) → ∀ t : ℝ, 0 < t →
    (Real.exp (2*t)-1) * dissipationAt ν t ≤ (d:ℝ)+1

/-- The two-beam lower bound and approximation identify the original target
with a bound on every normalized weak measure solution. -/
theorem measure_iff {d : ℕ} (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔ MeasureCap d := by
  constructor
  · intro h ν hv hn t ht
    obtain ⟨P,_,hp,hP⟩ := hn.axes
    have hm := P.standard_path zero_lt_one hv hP
    have hsup := standard_le_sup hm (static_estimate hd)
      (fun n => hm.smoothDatum (rescaling_reg n)) ht
    have hb : BddAbove (scaledSupremum d '' Ioi (0:ℝ)) := by
      refine ⟨Improved.bound d,?_⟩
      rintro _ ⟨r,hr,rfl⟩
      exact Improved.all_times hd hr
    have hc : scaledSupremum d t ≤ Twin.bestConstant d := le_csSup hb ⟨t,ht,rfl⟩
    rw [← (hv.frame_at (static_estimate hd) hn hp ht).2, ← h]
    exact le_trans (mul_le_mul_of_nonneg_left
      (ENNReal.toReal_mono (fixed_time_bounds (static_estimate hd) hd ht).1 hsup)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith)))) hc
  intro h
  rw [value_iff hd]
  intro f hf t ht
  have h₀ := (same_class hd).mp hf
  have hg := h₀.datum
  let g := JQHL.positivePart f
  have hn : Normalized (densityPath g 0) := by
    refine ⟨hg.weakEq.second _ le_rfl, ⟨?_⟩, hg.centered, hg.trace⟩
    exact (ENNReal.toReal_eq_one_iff _).mp hg.unit
  have hu := h _ hg.weakEq hn t ht
  have he : canonicalDensity (densityPath g t) =ᵐ[volume] f t :=
    ((hg.slices t ht.le).canonical_ae rfl).trans (h₀.slices t ht.le).ae
  rw [value, scale_ratio, (finite_split hd hf ht).2.2, Paper.production_eq (hf.1.slices t ht.le),
    ← closedD_congr he]
  exact hu

/-- Linear bound on entropy gain on every subinterval of positive times.
The convention entropyAt is the integral of f log f. -/
def EntropyCap (d : ℕ) : Prop :=
  ∀ ν : Curve d, Weak ν → Normalized (ν 0) → ∀ a b : ℝ, 0 < a → a < b →
    entropyAt ν a - entropyAt ν b ≤ (b-a) * (((d:ℝ)+1)/(Real.exp (2*a)-1))

theorem entropy_iff {d : ℕ} (hd : 2 ≤ d) :
    Twin.bestConstant d = (d:ℝ)+1 ↔ EntropyCap d := by
  rw [measure_iff hd]
  have sandwich (ν : Curve d) (hv : Weak ν) (hn : Normalized (ν 0))
      (a b : ℝ) (ha : 0 < a) (hab : a < b) :
      (b-a)*dissipationAt ν b ≤ entropyAt ν a - entropyAt ν b ∧
      entropyAt ν a - entropyAt ν b ≤ (b-a)*dissipationAt ν a := by
    have hm := (hv.production_antitone (static_estimate hd) hn).mono
      (show Icc a b ⊆ Ioi 0 from fun _ h => ha.trans_le h.1)
    have hi : IntegrableOn (dissipationAt ν) (Icc a b) := hm.integrableOn_isCompact isCompact_Icc
    have hc (w : ℝ) : IntegrableOn (fun _ => w) (Icc a b) := continuousOn_const.integrableOn_Icc
    have hconst (w : ℝ) : (∫ _ in Icc a b, w) = (b-a)*w := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le hab.le, smul_eq_mul]
    rw [hv.entropy_balance (static_estimate hd) hn ha hab, ← hconst, ← hconst]
    exact ⟨setIntegral_mono_on (hc _) hi measurableSet_Icc
      (fun x hx => hm hx (right_mem_Icc.mpr hab.le) hx.2),
      setIntegral_mono_on hi (hc _) measurableSet_Icc
      (fun x hx => hm (left_mem_Icc.mpr hab.le) hx hx.1)⟩
  have hpos (t : ℝ) (ht : 0 < t) : 0 < Real.exp (2*t)-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith))
  constructor
  · intro h ν hv hn a b ha hab
    apply (sandwich ν hv hn a b ha hab).2.trans
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hab.le)
    rw [le_div_iff₀ (hpos a ha),mul_comm]
    exact h ν hv hn a ha
  intro h ν hv hn b hb
  have hcont : ContinuousAt (fun a : ℝ => ((d:ℝ)+1)/(Real.exp (2*a)-1)) b :=
    continuousAt_const.div (by fun_prop) (hpos b hb).ne'
  rw [mul_comm, ← le_div_iff₀ (hpos b hb)]
  apply ge_of_tendsto (hcont.continuousWithinAt (s := Iio b))
  filter_upwards [Ioo_mem_nhdsLT hb] with a ha
  exact le_of_mul_le_mul_left ((sandwich ν hv hn a b ha.1 ha.2).1.trans
    (h ν hv hn a b ha.1 ha.2)) (sub_pos.mpr ha.2)

#print axioms measure_iff
#print axioms entropy_iff
end
end Landau.Sharp
