module

public import NewBounds.MeasureGap
public import NewBounds.Obstruction

@[expose] public section


namespace Landau.Velocity.Gap
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {d : ℕ} {μ : Measure (Space d)} {ν ξ : Curve d} {t : ℝ}

open Landau.Dynamics Landau.High Landau.Velocity.Improved
variable {a b r s : ℝ} {U : Path d} {M : ℝ → Fin d → ℝ}




variable {c : ℝ}



variable {C : ℝ}


open Atom

theorem beam_hot (hd : 2 ≤ d) (i : Fin d) :
    hotMass (diffusivity (Beams.pair i).start) = 1 := by
  apply le_antisymm (standard_bound (Beams.standard i) hd)
  have hd' : diagonal (Beams.pair i).start i = d := by
    rw [diagonal,rawMoment,Beams.integral_pair]
    simp only [Pi.neg_apply,neg_mul_neg,Beams.tip,Pi.smul_apply,smul_eq_mul,e,ite_true,mul_one,
      Real.mul_self_sqrt (Nat.cast_nonneg _)]
    ring
  have hz : diffusivity (Beams.pair i).start i = 0 := by rw [diffusivity,hd',sub_self,zero_div]
  have hm : i ∈ hotSet (diffusivity (Beams.pair i).start) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hz];norm_num⟩
  have hh := Finset.single_le_sum (s := hotSet (diffusivity (Beams.pair i).start))
    (f := fun j => 1-diffusivity (Beams.pair i).start j)
    (fun j hj => sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le) hm
  rw [hz,sub_zero] at hh
  exact hh

theorem beam_slope (i : Fin d) (h : MomentFlow ν) (he : ν 0 = (Beams.pair i).start) :
    Tendsto (fun t => t*imbalance (diffusivity (ν t))) (𝓝[>] (0:ℝ))
      (𝓝 (1/relaxationRate d)) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (thermalFactor d) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h' := (ht.const_mul (-relaxationRate d)).rexp
    rw [mul_zero,Real.exp_zero] at h'
    exact h'
  have hu := hh.div (exp_slope (relaxationRate d)) (relaxationRate_pos h.dim).ne'
  refine hu.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hp : 0 < t := ht'
  have hf : hotMass (diffusivity (ν t)) = thermalFactor d t := by
    have eq : hotMass (diffusivity (ν t)) =
        thermalFactor d t * hotMass (diffusivity (Beams.pair i).start) := by
      apply affine _ _ (thermalFactor_pos d t)
      intro j
      rw [h.prescribed_eq hp.le,he,prescribed]
      ring
    rw [eq,beam_hot h.dim i,mul_one]
  rw [Pi.div_apply,imbalance,hf,div_div_eq_mul_div]
  unfold thermalFactor
  ring

/-- A necessary loss in the quadratic coefficient when keeping the
original anisotropic penalty. A concentrated collinear law tests both
singular terms at the same scale. -/
theorem obstruction (hd : 2 ≤ d) (hC : 0 < C) (hP : Penalized d C) :
    2/C + 1/(128*(relaxationRate d)^2*(((d:ℝ)+1)/2)^2) ≤ 2/((d:ℝ)+1) := by
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨ν,h,he⟩ := (Beams.standard i).existence hd
  have hl := (h.toNormalizedWeak.toWeak.atomic (static_estimate hd)
    (Beams.normalized i) he).production
  rw [Beams.exceptional i hd] at hl
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (ht.mul_const C).add hl
  rw [zero_mul,zero_add] at hh
  have hA : 0 < ((d:ℝ)+1)/2 := by positivity
  have hq : Tendsto (fun t => (1-ratio C (dissipationAt ν t))/t)
      (𝓝[>] (0:ℝ)) (𝓝 (C/(((d:ℝ)+1)/2))) := by
    refine (tendsto_const_nhds.div hh hA.ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    have hp : 0 < t := ht'
    have hn : 0 ≤ dissipationAt ν t := ENNReal.toReal_nonneg
    rw [Pi.div_apply,← mul_add,ratio]
    field_simp
    ring
  rw [show 2/((d:ℝ)+1) = 1/(((d:ℝ)+1)/2) by rw [div_div_eq_mul_div,one_mul]]
  refine local_obstruction hC hA (relaxationRate_pos hd) hq (beam_slope i h he) ?_
  intro x y hx hxy
  have hv := measures h hC hP hx le_rfl hxy.le
  rw [charge,sub_self,mul_zero,Real.exp_zero,one_mul] at hv
  convert hv using 2
  ring

/-- In particular the unpenalized short-time threshold d+1 is
incompatible with this specific positive remainder. -/
theorem strict_lower (hd : 2 ≤ d) (hC : 0 < C) (hP : Penalized d C) :
    (d:ℝ)+1 < C := by
  have hk := relaxationRate_pos hd
  have hq : 0 < (d:ℝ)+1 := by positivity
  have hi := obstruction hd hC hP
  have hg : 2/C < 2/((d:ℝ)+1) :=
    lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) hi
  rw [div_lt_div_iff₀ hC hq] at hg
  linarith only [hg]

theorem no_endpoint (hd : 2 ≤ d) : ¬Penalized d ((d:ℝ)+1) := by
  intro h
  exact (lt_irrefl _ (strict_lower hd (by positivity) h))

end
end Landau.Velocity.Gap
