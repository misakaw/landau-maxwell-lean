module
public import Sharp.CenterTransfer28
public import Sharp.CenterPoint28
public import Sharp.PeakCompactMax28
public import Sharp.ThinElliptic28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom

/-- Increasing the lower bound on the transverse moment shrinks the
admissible set, with the original smooth solution requirement unchanged. -/
theorem antitone (hd : 2 ≤ d) (ht : 0 < t) (hab : a ≤ b) :
    Thin.restricted d b t ≤ Thin.restricted d a t := by
  refine mul_le_mul_of_nonneg_left
    (ENNReal.toReal_mono (Thin.sup_finite hd ht a) ?_) (Peak.exp_pos ht).le
  refine iSup_le fun f => iSup_le fun hf => iSup_le fun h => ?_
  have ha : Thin.Away (densityMeasure (f 0)) a :=
    fun w hw => (mul_le_mul_of_nonneg_left hab (order_pos hd).le).trans (h w hw)
  exact le_iSup_of_le f (le_iSup_of_le hf (le_iSup_of_le ha le_rfl))

variable [NeZero d]

theorem point_cont (d : ℕ) [NeZero d] : Continuous (point d) := by
  refine continuous_const.prodMk (continuous_pi fun k => ?_)
  cases k using Fin.cases with
  | zero => simp only [Fin.cases_zero]; exact continuous_const
  | succ i =>
    simp only [Fin.cases_succ,theta]
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]; fun_prop
    · simp only [ite_eq_right hi]; fun_prop

/-- The lower bound transfers at the boundary of the constraint by
approaching the prescribed covariance through strictly admissible ones. -/
theorem border (hd : 2 ≤ d) (hb : b ∈ Ico (0:ℝ) 1) (ht : 0 < t) :
    Peak.value (point d b) t ≤ Thin.restricted d b t := by
  have h : b ∈ Icc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have hc : Tendsto (fun s => (point d s,t)) (𝓝[>] b)
      (𝓝[ {p : Peak.Point (d+1) d × ℝ | Peak.Valid p.1 ∧ 0 < p.2} ] (point d b,t)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(((point_cont d).tendsto b).mono_left nhdsWithin_le_nhds).prodMk_nhds
      tendsto_const_nhds,?_⟩
    filter_upwards [Ioo_mem_nhdsGT hb.2] with s hs
    exact ⟨valid ⟨hb.1.trans hs.1.le,hs.2.le⟩,ht⟩
  have hc' := (Peak.continuous_value hd (d+1) (x := (point d b,t))
    ⟨valid h,ht⟩).tendsto.comp hc
  apply le_of_tendsto hc'
  filter_upwards [Ioo_mem_nhdsGT hb.2] with s hs
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hb.1.trans hs.1.le,hs.2.le⟩
  exact relaxed_le hd (valid hs') h (fun i => hs.1.trans_le (lower hd hs' i)) ht

#print axioms border

end Center

end
end Landau.Sharp
