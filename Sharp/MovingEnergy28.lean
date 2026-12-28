module
public import Sharp.MovingLabel28
public import Sharp.ClockTag
public import Sharp.MovingRegular28
public import Sharp.SmallParabolicProfile28
public import Sharp.ChordSlopes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk Landau.Velocity.Atom MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option linter.style.haveILetI false

variable {d : ℕ} {ι : Type*} [Fintype ι]

/-- The label cloud itself has uniformly controlled rescaled radius whenever
the distinguished diffusivity divided by the horizon is bounded. -/
theorem Cloud.moving_label_r2 (A : Cloud ι d) (j : Fin d) {h : ℝ}
    (hh : 0 < h) (hd : 2 ≤ d) (hs : Standard A.start) :
    (∑ k, A.p k * r2 (Moving.label j h (A.z k))) =
      diagonal A.start j + order d * (diffusivity A.start j / h) := by
  classical
  have hcoord (i : Fin d) :
      (∑ k, A.p k * (Moving.label j h (A.z k) i)^2) =
        if i = j then diagonal A.start i else diagonal A.start i / h :=
    Cloud.moving_label_second A j i hh
  have hsplit (f : Fin d → ℝ) :
      (∑ i, if i = j then f i else f i / h) =
        f j + (∑ i ∈ Finset.univ.erase j, f i) / h := by
    let g : Fin d → ℝ := fun i => if i = j then f i else f i / h
    have hsum := (Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)).symm
    calc
      (∑ i, if i = j then f i else f i / h) =
          g j + ∑ i ∈ Finset.univ.erase j, g i := by
              exact hsum
      _ = f j + (∑ i ∈ Finset.univ.erase j, f i) / h := by
        simp only [g, ite_true]
        congr 1
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro i hi
        have hne : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [hne]
  have htrans :
      (∑ i ∈ Finset.univ.erase j, diagonal A.start i) =
        order d * diffusivity A.start j := by
    have htrace := hs.trace
    have hsplitTrace := Finset.add_sum_erase Finset.univ
      (diagonal A.start) (Finset.mem_univ j)
    rw [htrace] at hsplitTrace
    unfold diffusivity
    have hq : order d ≠ 0 := ne_of_gt (order_pos hd)
    field_simp
    linarith
  calc
    (∑ k, A.p k * r2 (Moving.label j h (A.z k))) =
        ∑ i, if i = j then diagonal A.start i else diagonal A.start i / h := by
          calc
            (∑ k, A.p k * r2 (Moving.label j h (A.z k))) =
                ∑ k, A.p k * ∑ i, (Moving.label j h (A.z k) i)^2 := by
                  simp only [r2]
            _ = ∑ i, ∑ k, A.p k * (Moving.label j h (A.z k) i)^2 := by
                  calc
                    (∑ k, A.p k * ∑ i, (Moving.label j h (A.z k) i)^2) =
                        ∑ k, ∑ i, A.p k * (Moving.label j h (A.z k) i)^2 := by
                          apply Finset.sum_congr rfl
                          intro k hk
                          rw [Finset.mul_sum]
                    _ = ∑ i, ∑ k, A.p k * (Moving.label j h (A.z k) i)^2 :=
                          Finset.sum_comm
            _ = ∑ i, if i = j then diagonal A.start i else diagonal A.start i / h := by
                  congr 1
                  funext i
                  exact hcoord i
    _ = diagonal A.start j +
          (∑ i ∈ Finset.univ.erase j, diagonal A.start i) / h := by
            exact hsplit (diagonal A.start)
    _ = diagonal A.start j + order d * (diffusivity A.start j / h) := by
          rw [htrans]
          ring

#print axioms Cloud.moving_label_r2

theorem Cloud.moving_label_r2_le (A : Cloud ι d) (j : Fin d) {h R : ℝ}
    (hh : 0 < h) (hd : 2 ≤ d) (hs : Standard A.start)
    (hR : diffusivity A.start j / h ≤ R) :
    (∑ k, A.p k * r2 (Moving.label j h (A.z k))) ≤ (d:ℝ) + order d * R := by
  rw [Cloud.moving_label_r2 A j hh hd hs]
  exact add_le_add (hs.second_bound j)
    (mul_le_mul_of_nonneg_left hR (order_pos hd).le)

#print axioms Cloud.moving_label_r2_le

variable [NeZero d]

/-- Averaging the squared displacement from the original atom over all
conditional laws gives the clock variance plus the deterministic mean shift. -/

theorem Cloud.weighted_atAtom_displacement_second (A : Cloud ι d)
    (E : Experiment d) (hd : 2 ≤ d) (hs : Standard A.start) (t : ℝ)
    (ht : 0 < t) (i : Fin d) :
    (∑ k, A.p k * ∫ p, (clockPosition E A.start t p i - p.2 i)^2
        ∂A.atAtom E k) =
      clockVar A.start t i +
        (1-Real.exp (-2*t))^2 * diagonal A.start i := by
  let u : ℝ := Real.exp (-2*t)
  let f : World d → ℝ := fun p =>
    (clockPosition E A.start t p i-p.2 i)^2
  let F : Curve d := Walk.evolution A.start 1
  have hzero : F 0 = A.start := Walk.evolution_zero _
  have hflow : MomentFlow F := Walk.solution hs hd zero_lt_one
  have hv := clock_center_variance E hflow hzero ht i
  have hlabel := clock_label_square E hs i
  have hmean := clock_label_mean E hflow hzero ht i
  have hc0 := hmean.sub (hlabel.scale u)
  have hc : Mean (E.P.prod A.start) 0
      (fun p => p.2 i*(clockPosition E A.start t p i-u*p.2 i)) := by
    refine (Mean.change_value hc0 ?_).congr ?_
    · simp only [u]
      ring
    · intro p
      simp only [u]
      ring
  have hall : Mean (E.P.prod A.start)
      (clockVar A.start t i+(u-1)^2*diagonal A.start i) f := by
    have hsum := ((hv.add (hc.scale (2*(u-1)))).add
      (hlabel.scale ((u-1)^2)))
    refine (Mean.change_value hsum ?_).congr ?_
    · simp only [u]
      ring
    · intro p
      simp only [f,u]
      unfold clockCentered
      ring
  have hmix := Cloud.mixture_space E A
  have hfi (k : ι) : Integrable f (A.atAtom E k) := by
    obtain ⟨c,hc',hP⟩ := clock_atAtom_bound E A k
    exact hall.integrable.of_measure_le_smul hc' hP
  have hsum : (∫ p, f p ∂(E.P.prod A.start)) =
      ∑ k, A.p k * ∫ p, f p ∂A.atAtom E k := by
    rw [hmix,integral_finsetSum_measure
      (μ := fun k => ENNReal.ofReal (A.p k) • A.atAtom E k)
      (fun k hk => (hfi k).smul_measure ENNReal.ofReal_ne_top)]
    apply Finset.sum_congr rfl
    intro k hk
    rw [integral_smul_measure,ENNReal.toReal_ofReal (A.positive k).le,smul_eq_mul]
  rw [← hsum, hall.value]
  simp only [u]
  congr 1
  ring

#print axioms Cloud.weighted_atAtom_displacement_second

theorem Cloud.weighted_tag_displacement_second (A : Cloud ι d)
    (E : Experiment d) (hd : 2 ≤ d) (hs : Standard A.start) (t : ℝ)
    (ht : 0 < t) (i : Fin d) :
    (∑ k, A.p k * ∫ x, (x i-(A.z k) i)^2 ∂tagFlow A k t) =
      clockVar A.start t i +
        (1-Real.exp (-2*t))^2 * diagonal A.start i := by
  have hbase := Cloud.weighted_atAtom_displacement_second A E hd hs t ht i
  have hbranch (k : ι) :
      (∫ x, (x i-(A.z k) i)^2 ∂tagFlow A k t) =
        ∫ p, (clockPosition E A.start t p i-p.2 i)^2 ∂A.atAtom E k := by
    let f : World d → ℝ := fun p => (clockPosition E A.start t p i-p.2 i)^2
    let g : Space d → ℝ := fun x => (x i-(A.z k) i)^2
    have hsec : SecondMoments (tagFlow A k t) := by
      change SecondMoments (tagLaw A.start (A.z k) 1 t)
      exact (Cloud.tagged_branches hs hd zero_lt_one k).1.second t ht.le
    have hprob : IsProbabilityMeasure (tagFlow A k t) := by
      change IsProbabilityMeasure (tagLaw A.start (A.z k) 1 t)
      exact (Cloud.tagged_branches hs hd zero_lt_one k).1.prob t ht.le
    haveI := hprob
    have hg : Integrable g (tagFlow A k t) := by
      have hmem := (hsec.velocity i).sub (memLp_const ((A.z k) i))
      exact hmem.integrable_sq
    have hmp := clock_conditional E hd hs ht k
    have heqTag : tagFlow A k t = (A.atAtom E k).map (clockPosition E A.start t) :=
      hmp.map_eq.symm
    have hprobAtom : IsProbabilityMeasure (A.atAtom E k) := clock_atAtom_prob E A k
    haveI := hprobAtom
    have hx : MemLp (fun p => clockPosition E A.start t p i) 2 (A.atAtom E k) :=
      (hsec.velocity i).comp_measurePreserving hmp
    have hfix : ∀ᵐ p ∂A.atAtom E k, p.2 i = (A.z k) i := by
      rw [A.atAtom_eq E k]
      rw [ae_map_iff (by fun_prop)
        (measurableSet_eq_fun (by fun_prop) measurable_const)]
      filter_upwards with w
      rfl
    have hz : MemLp (fun p : World d => p.2 i) 2 (A.atAtom E k) :=
      (memLp_congr_ae hfix).mpr (memLp_const ((A.z k) i))
    have hf : Integrable f (A.atAtom E k) := (hx.sub hz).integrable_sq
    have hfixed : MemLp (fun _ : World d => (A.z k) i) 2 (A.atAtom E k) :=
      memLp_const _
    have hcomp : Integrable (fun p => g (clockPosition E A.start t p))
        (A.atAtom E k) := by
      have hmem := hx.sub hfixed
      exact hmem.integrable_sq
    have hgMap : Integrable g ((A.atAtom E k).map (clockPosition E A.start t)) := by
      rw [← heqTag]
      exact hg
    have hleft : (∫ x, g x ∂tagFlow A k t) =
        ∫ p, g (clockPosition E A.start t p) ∂A.atAtom E k := by
      rw [heqTag, integral_map (clock_meas E A.start t).aemeasurable
        hgMap.aestronglyMeasurable]
    have hfMap : Integrable f (E.P.map (fun w => (w,(A.z k)))) := by
      rw [← A.atAtom_eq E k]
      exact hf
    have hcompMap : Integrable (fun p => g (clockPosition E A.start t p))
        (E.P.map (fun w => (w,(A.z k)))) := by
      rw [← A.atAtom_eq E k]
      exact hcomp
    have hcompIntegral :
        (∫ p, g (clockPosition E A.start t p) ∂A.atAtom E k) =
          ∫ w, g (clockPosition E A.start t (w,(A.z k))) ∂E.P := by
      rw [A.atAtom_eq E k]
      rw [integral_map (by fun_prop) hcompMap.aestronglyMeasurable]
    have hright : (∫ p, f p ∂A.atAtom E k) =
        ∫ w, f (w,(A.z k)) ∂E.P := by
      rw [A.atAtom_eq E k]
      rw [integral_map (by fun_prop) hfMap.aestronglyMeasurable]
    rw [hleft,hright]
    rw [hcompIntegral]
  calc
    (∑ k, A.p k * ∫ x, (x i-(A.z k) i)^2 ∂tagFlow A k t) =
        ∑ k, A.p k * ∫ p, (clockPosition E A.start t p i-p.2 i)^2 ∂A.atAtom E k := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [hbranch k]
    _ = clockVar A.start t i+(1-Real.exp (-2*t))^2*diagonal A.start i := hbase

#print axioms Cloud.weighted_tag_displacement_second

theorem Cloud.component_weight_eq (A : Cloud ι d) (j : Fin d)
    (hd : 2 ≤ d) (hs : Standard A.start) (t : ℝ) (ht : 0 < t) (k : ι) :
    (∫ y, weight y ∂Moving.component A j k t) =
      1 + ∑ i, (∫ x, (x i-(A.z k) i)^2 ∂tagFlow A k t) /
        Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2 := by
  let μout := Moving.component A j k t
  let μtag := tagFlow A k t
  let f : Space d → ℝ := fun x => weight (toAtom (Moving.frame j) (A.z k) t x)
  have hsec : SecondMoments μtag := by
    change SecondMoments (tagLaw A.start (A.z k) 1 t)
    exact (Cloud.tagged_branches hs hd zero_lt_one k).1.second t ht.le
  have hprob : IsProbabilityMeasure μtag := by
    change IsProbabilityMeasure (tagLaw A.start (A.z k) 1 t)
    exact (Cloud.tagged_branches hs hd zero_lt_one k).1.prob t ht.le
  letI := hprob
  have hcoord (l : Fin d) : Integrable
      (fun x => ((x l-(A.z k) l)/Landau.Velocity.Atom.width (Moving.frame j) t l)^2) μtag := by
    have hmem := (hsec.velocity l).sub (memLp_const ((A.z k) l))
    have hsq : Integrable (fun x => (x l-(A.z k) l)^2) μtag := hmem.integrable_sq
    have hw : Landau.Velocity.Atom.width (Moving.frame j) t l ≠ 0 :=
      (Landau.Velocity.Atom.width_pos _ ht l).ne'
    convert hsq.const_mul (1/Landau.Velocity.Atom.width (Moving.frame j) t l ^ 2) using 1
    · ext x
      field_simp [hw]
  have hf : Integrable f μtag := by
    have hsum : Integrable (fun x => 1 + ∑ l,
        ((x l-(A.z k) l)/Landau.Velocity.Atom.width (Moving.frame j) t l)^2) μtag := by
      exact (integrable_const (1:ℝ)).add (integrable_finsetSum _ fun l hl => hcoord l)
    exact hsum.congr (Eventually.of_forall fun x => by
      simp [f,weight,r2,toAtom])
  have htag : μout.map (fromAtom (Moving.frame j) (A.z k) t) = μtag := by
    simpa [μout,μtag,Moving.component,Moving.output] using Moving.tag_eq hd hs j ht k
  have hmap : μout = μtag.map (toAtom (Moving.frame j) (A.z k) t) := by
    rw [← htag,Measure.map_map (toAtom_cont _ _ _).measurable
      (fromAtom_smooth _ _ _).continuous.measurable]
    simp [Function.comp_def,to_from _ _ ht]
  have hwMeas : Measurable (weight (d := d)) := weight_cont.measurable
  have hfMap : Integrable weight (μtag.map (toAtom (Moving.frame j) (A.z k) t)) := by
    exact (integrable_map_measure hwMeas.aestronglyMeasurable
      (toAtom_cont _ _ _).measurable.aemeasurable).mpr hf
  have hInt : (∫ y, weight y ∂μout) = ∫ x, f x ∂μtag := by
    rw [hmap,integral_map (toAtom_cont _ _ _).measurable.aemeasurable
      hfMap.aestronglyMeasurable]
  rw [hInt]
  have hsum : (∫ x, f x ∂μtag) = 1 + ∑ l,
      (∫ x, (x l-(A.z k) l)^2 ∂μtag) /
        Landau.Velocity.Atom.width (Moving.frame j) t l ^ 2 := by
    have hfun : f = fun x => 1 + ∑ l,
        ((x l-(A.z k) l)/Landau.Velocity.Atom.width (Moving.frame j) t l)^2 := by
      funext x
      simp [f,weight,r2,toAtom]
    rw [hfun]
    have hcoordsum : Integrable (fun x => ∑ l,
        ((x l-(A.z k) l)/Landau.Velocity.Atom.width (Moving.frame j) t l)^2) μtag :=
      integrable_finsetSum _ fun l hl => hcoord l
    rw [integral_add (integrable_const (1:ℝ)) hcoordsum]
    rw [integral_finsetSum Finset.univ (fun l hl => hcoord l)]
    simp only [integral_const]
    have hμ : μtag.real Set.univ = 1 := by simp
    rw [hμ]
    simp only [one_smul]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hw : Landau.Velocity.Atom.width (Moving.frame j) t l ≠ 0 :=
      (Landau.Velocity.Atom.width_pos _ ht l).ne'
    have hscale : (fun x : Space d =>
        ((x l-(A.z k) l)/Landau.Velocity.Atom.width (Moving.frame j) t l)^2) =
        fun x => (1/Landau.Velocity.Atom.width (Moving.frame j) t l ^ 2) *
          (x l-(A.z k) l)^2 := by
      funext x
      field_simp [hw]
    rw [hscale,integral_const_mul]
    field_simp [hw]
  rw [hsum]

#print axioms Cloud.component_weight_eq

theorem Cloud.weighted_component_weight (A : Cloud ι d) (j : Fin d)
    (E : Experiment d) (hd : 2 ≤ d) (hs : Standard A.start) (t : ℝ) (ht : 0 < t) :
    (∑ k, A.p k * ∫ y, weight y ∂Moving.component A j k t) =
      1 + ∑ i, (clockVar A.start t i +
        (1-Real.exp (-2*t))^2*diagonal A.start i) /
          Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2 := by
  calc
    (∑ k, A.p k * ∫ y, weight y ∂Moving.component A j k t) =
        ∑ k, A.p k * (1 + ∑ i,
          (∫ x, (x i-(A.z k) i)^2 ∂tagFlow A k t) /
            Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2) := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Cloud.component_weight_eq A j hd hs t ht k]
    _ = (∑ k, A.p k) + ∑ i,
          (∑ k, A.p k * ∫ x, (x i-(A.z k) i)^2 ∂tagFlow A k t) /
            Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2 := by
          simp_rw [mul_add]
          simp_rw [Finset.mul_sum]
          simp only [Finset.sum_add_distrib,mul_one]
          rw [Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          calc
            (∑ k, A.p k * ((∫ x, (x i-(A.z k) i)^2 ∂tagFlow A k t) /
                Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2)) =
                ∑ k, (A.p k * ∫ x, (x i-(A.z k) i)^2 ∂tagFlow A k t) /
                  Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2 := by
                    apply Finset.sum_congr rfl
                    intro k hk
                    ring
            _ = (∑ k, A.p k * ∫ x, (x i-(A.z k) i)^2 ∂tagFlow A k t) /
                Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2 := by
                  rw [Finset.sum_div]
    _ = 1 + ∑ i,
          (clockVar A.start t i +
            (1-Real.exp (-2*t))^2*diagonal A.start i) /
              Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2 := by
          rw [A.total]
          congr 1
          apply Finset.sum_congr rfl
          intro i hi
          rw [Cloud.weighted_tag_displacement_second A E hd hs t ht i]

#print axioms Cloud.weighted_component_weight

theorem Cloud.weighted_component_weight_axis (A : Cloud ι d) (j : Fin d)
    (E : Experiment d) (hd : 2 ≤ d) (hs : Standard A.start) (t : ℝ) (ht : 0 < t) :
    (∑ k, A.p k * ∫ y, weight y ∂Moving.component A j k t) =
      1 + (clockVar A.start t j +
        (1-Real.exp (-2*t))^2*Landau.Velocity.diagonal A.start j)/t^2 +
        (∑ i ∈ Finset.univ.erase j,
          (clockVar A.start t i+(1-Real.exp (-2*t))^2*Landau.Velocity.diagonal A.start i))/t := by
  rw [Cloud.weighted_component_weight A j E hd hs t ht]
  let D : Fin d → ℝ := fun i => clockVar A.start t i +
    (1-Real.exp (-2*t))^2*Landau.Velocity.diagonal A.start i
  have hwidth (i : Fin d) : Landau.Velocity.Atom.width (Moving.frame j) t i =
      if i=j then t else Real.sqrt t := Moving.width_eq hd j t i
  have hsplit : (∑ i, D i / Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2) =
      D j/t^2+(∑ i ∈ Finset.univ.erase j, D i)/t := by
    let g : Fin d → ℝ := fun i => D i /
      (if i=j then t else Real.sqrt t)^2
    calc
      (∑ i, D i / Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2) =
          ∑ i, g i := by
            apply Finset.sum_congr rfl
            intro i hi
            simp [g,hwidth]
      _ = g j + ∑ i ∈ Finset.univ.erase j, g i :=
            (Finset.add_sum_erase Finset.univ g (Finset.mem_univ j)).symm
      _ = D j/t^2+(∑ i ∈ Finset.univ.erase j, D i)/t := by
            rw [Finset.sum_div]
            congr 1
            · simp [g]
            · apply Finset.sum_congr rfl
              intro i hi
              have hne : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [g,hne,Real.sq_sqrt ht.le]
  change 1 + (∑ i, D i /
      Landau.Velocity.Atom.width (Moving.frame j) t i ^ 2) = _
  rw [hsplit]
  simp only [D]
  ring

#print axioms Cloud.weighted_component_weight_axis

omit [NeZero d] in
theorem clockVar_total (μ : Measure (Space d)) (hs : Standard μ) (t : ℝ) :
    (∑ i, clockVar μ t i) = (d:ℝ)*(1-Real.exp (-4*t)) := by
  have htemp : (∑ i, clockTemp μ t i) = (d:ℝ) := by
    unfold clockTemp
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← Finset.mul_sum,Finset.sum_sub_distrib,hs.trace]
    simp
  have hu : Real.exp (-2*t)^2 = Real.exp (-4*t) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  unfold clockVar
  rw [Finset.sum_sub_distrib,htemp,← Finset.mul_sum,hs.trace,hu]
  ring

#print axioms clockVar_total

theorem Cloud.weighted_component_weight_le (A : Cloud ι d) (j : Fin d)
    (E : Experiment d) (hd : 2 ≤ d) (hs : Standard A.start) (t : ℝ) (ht : 0 < t) :
    (∑ k, A.p k * ∫ y, weight y ∂Moving.component A j k t) ≤
      1 + clockVar A.start t j/t^2 +
        (d:ℝ)*((1-Real.exp (-2*t))/t)^2 +
        (d:ℝ)*((1-Real.exp (-2*t))/t)*(1+Real.exp (-2*t)) +
        (d:ℝ)*t*((1-Real.exp (-2*t))/t)^2 := by
  rw [Cloud.weighted_component_weight_axis A j E hd hs t ht]
  let u : ℝ := Real.exp (-2*t)
  let s : ℝ := (1-u)/t
  have hu : u^2 = Real.exp (-4*t) := by
    unfold u
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have hvarTotal := clockVar_total A.start hs t
  have hvarSplit : clockVar A.start t j +
      (∑ i ∈ Finset.univ.erase j, clockVar A.start t i) =
        (d:ℝ)*(1-u^2) := by
    have h := Finset.add_sum_erase Finset.univ
      (clockVar A.start t) (Finset.mem_univ j)
    rw [hvarTotal,hu.symm] at h
    exact h
  have hdiagSplit : Landau.Velocity.diagonal A.start j +
      (∑ i ∈ Finset.univ.erase j, Landau.Velocity.diagonal A.start i) = (d:ℝ) :=
    by
      have h := Finset.add_sum_erase Finset.univ
        (Landau.Velocity.diagonal A.start) (Finset.mem_univ j)
      rw [hs.trace] at h
      exact h
  have hvj : 0 ≤ clockVar A.start t j :=
    (clockVar_pos hd hs ht j).le
  have hDj : Landau.Velocity.diagonal A.start j ≤ (d:ℝ) := hs.second_bound j
  have hsumVar :
      (∑ i ∈ Finset.univ.erase j, clockVar A.start t i) ≤ (d:ℝ)*(1-u^2) := by
    linarith [hvarSplit]
  have hsumDiag :
      (∑ i ∈ Finset.univ.erase j, Landau.Velocity.diagonal A.start i) ≤ (d:ℝ) := by
    linarith [hdiagSplit,hs.diag_nonneg j]
  have haxis :
      (clockVar A.start t j + (1-u)^2*Landau.Velocity.diagonal A.start j)/t^2 ≤
        clockVar A.start t j/t^2 + (d:ℝ)*(1-u)^2/t^2 := by
    have hnonneg : 0 ≤ (1-u)^2/t^2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have hmul := mul_le_mul_of_nonneg_left hDj hnonneg
    field_simp
    nlinarith
  have htrans :
      ((∑ i ∈ Finset.univ.erase j,
        (clockVar A.start t i+(1-u)^2*Landau.Velocity.diagonal A.start i))/t) ≤
        (d:ℝ)*(1-u^2)/t+(d:ℝ)*(1-u)^2/t := by
    have hdecomp :
        (∑ i ∈ Finset.univ.erase j,
          (clockVar A.start t i+(1-u)^2*Landau.Velocity.diagonal A.start i)) =
          (∑ i ∈ Finset.univ.erase j, clockVar A.start t i) +
            (1-u)^2*(∑ i ∈ Finset.univ.erase j, Landau.Velocity.diagonal A.start i) := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
    have hmul := mul_le_mul_of_nonneg_left hsumDiag (sq_nonneg (1-u))
    have hsumParts :
          (∑ i ∈ Finset.univ.erase j, clockVar A.start t i) +
            (1-u)^2*(∑ i ∈ Finset.univ.erase j, Landau.Velocity.diagonal A.start i) ≤
          (d:ℝ)*(1-u^2)+(d:ℝ)*(1-u)^2 := by
      linarith [hsumVar,hmul]
    have hsum :
        (∑ i ∈ Finset.univ.erase j,
          (clockVar A.start t i+(1-u)^2*Landau.Velocity.diagonal A.start i)) ≤
          (d:ℝ)*(1-u^2)+(d:ℝ)*(1-u)^2 := by
      rw [hdecomp]
      exact hsumParts
    have hdiv := div_le_div_of_nonneg_right hsum ht.le
    rw [add_div] at hdiv
    exact hdiv
  have hExp : Real.exp (-4*t) = u^2 := hu.symm
  have hconvert :
      clockVar A.start t j/t^2 + (d:ℝ)*(1-u)^2/t^2 +
        (d:ℝ)*(1-u^2)/t+(d:ℝ)*(1-u)^2/t =
      clockVar A.start t j/t^2 + (d:ℝ)*s^2+
        (d:ℝ)*s*(1+u)+(d:ℝ)*t*s^2 := by
    simp only [s]
    field_simp [ne_of_gt ht]
    ring
  have hsmall := add_le_add haxis htrans
  calc
    1 + (clockVar A.start t j+(1-u)^2*Landau.Velocity.diagonal A.start j)/t^2 +
        (∑ i ∈ Finset.univ.erase j,
          (clockVar A.start t i+(1-u)^2*Landau.Velocity.diagonal A.start i))/t =
      1 + ((clockVar A.start t j+(1-u)^2*Landau.Velocity.diagonal A.start j)/t^2 +
        (∑ i ∈ Finset.univ.erase j,
          (clockVar A.start t i+(1-u)^2*Landau.Velocity.diagonal A.start i))/t) := by ring
    _ ≤ 1 + (clockVar A.start t j/t^2 + (d:ℝ)*(1-u)^2/t^2 +
        (d:ℝ)*(1-u^2)/t+(d:ℝ)*(1-u)^2/t) := by
          convert add_le_add_right hsmall 1 using 1
          ring
    _ = 1 + (clockVar A.start t j/t^2 + (d:ℝ)*s^2 +
        (d:ℝ)*s*(1+u)+(d:ℝ)*t*s^2) := by rw [hconvert]
    _ = 1 + clockVar A.start t j/t^2 +
        (d:ℝ)*((1-Real.exp (-2*t))/t)^2 +
        (d:ℝ)*((1-Real.exp (-2*t))/t)*(1+Real.exp (-2*t)) +
        (d:ℝ)*t*((1-Real.exp (-2*t))/t)^2 := by simp [u,s]; ring

#print axioms Cloud.weighted_component_weight_le

theorem Moving.moment_bound {I : ℕ → Type*} [∀ n, Fintype (I n)]
    {A : ∀ n, Cloud (I n) d} {τ : ℕ → ℝ} {c : ℝ}
    (j : Fin d) (hd : 2 ≤ d) (hs : ∀ n, Standard (A n).start)
    (ht : Tendsto τ atTop (𝓝[>] (0:ℝ)))
    (hc : Tendsto (fun n => diffusivity (A n).start j / τ n) atTop (𝓝 c)) :
    ∃ M : ℝ, ∀ᶠ n in atTop,
      (∑ k, (A n).p k * ∫ x, weight x ∂Moving.component (A n) j k (τ n)) ≤ M := by
  let E : Experiment d := Classical.choice (nonempty_experiment (d := d))
  let slope : ℕ → ℝ := fun n => (1-Real.exp (-2*τ n))/τ n
  let hot : ℕ → ℝ := fun n => clockVar (A n).start (τ n) j/(τ n)^2
  let upper : ℕ → ℝ := fun n =>
    1+hot n+(d:ℝ)*(slope n)^2+(d:ℝ)*slope n*(1+Real.exp (-2*τ n))+
      (d:ℝ)*τ n*(slope n)^2
  have hhot : Tendsto hot atTop (𝓝 (2*relaxationRate d+4*c)) := by
    simpa [hot] using Small.hot_variance hd ht hc
  have hsl0 : Tendsto (fun t : ℝ => (1-Real.exp (-2*t))/t) (𝓝[>] (0:ℝ))
      (𝓝 (2:ℝ)) := by
    apply Chord.first_limit (f := fun t : ℝ => 1-Real.exp (-2*t))
    · simp
    · have h := (((hasDerivAt_id' (0:ℝ)).const_mul (-2)).exp).const_sub 1
      convert h using 1
      norm_num
  have hsl : Tendsto slope atTop (𝓝 (2:ℝ)) := by
    simpa only [slope,Function.comp_def] using hsl0.comp ht
  have hu0 : Tendsto (fun n => Real.exp (-2*τ n)) atTop (𝓝 (1:ℝ)) := by
    have hcont : Continuous (fun t : ℝ => Real.exp (-2*t)) := by fun_prop
    have h := hcont.continuousAt.tendsto.comp (Small.zero_time ht)
    simpa only [Function.comp_def, mul_zero, Real.exp_zero] using h
  have hsquare : Tendsto (fun n => (slope n)^2) atTop (𝓝 (4:ℝ)) := by
    simpa only [show (2:ℝ)^2=4 by norm_num] using hsl.pow 2
  have hcross : Tendsto (fun n => slope n*(1+Real.exp (-2*τ n))) atTop (𝓝 (4:ℝ)) := by
    have hh := hsl.mul (hu0.const_add 1)
    simpa only [slope,Function.comp_def,show (2:ℝ)*(1+1)=4 by norm_num] using hh
  have htime : Tendsto τ atTop (𝓝 (0:ℝ)) := Small.zero_time ht
  have htsquare : Tendsto (fun n => τ n*(slope n)^2) atTop (𝓝 (0:ℝ)) := by
    simpa using htime.mul hsquare
  have hupper : Tendsto upper atTop
      (𝓝 (1+(2*relaxationRate d+4*c)+(d:ℝ)*4+(d:ℝ)*4+(d:ℝ)*0)) := by
    have h0 : Tendsto (fun n : ℕ => (1:ℝ)+hot n) atTop
        (𝓝 (1+(2*relaxationRate d+4*c))) := by
      simpa using (tendsto_const_nhds.add hhot)
    have h1 := h0.add (hsquare.const_mul (d:ℝ))
    have h2 := h1.add (hcross.const_mul (d:ℝ))
    have hh := h2.add (htsquare.const_mul (d:ℝ))
    convert hh using 1
    funext n
    simp only [upper,hot,slope]
    ring_nf
  have hnear : ∀ᶠ n in atTop, upper n <
      1+(2*relaxationRate d+4*c)+(d:ℝ)*4+(d:ℝ)*4+(d:ℝ)*0+1 :=
    hupper.eventually (Iio_mem_nhds (by linarith))
  refine ⟨1+(2*relaxationRate d+4*c)+(d:ℝ)*4+(d:ℝ)*4+(d:ℝ)*0+1, ?_⟩
  filter_upwards [ht.eventually self_mem_nhdsWithin,hnear] with n hn hb
  have hle := Cloud.weighted_component_weight_le (A n) j E hd (hs n) (τ n) hn
  simpa [upper,hot,slope] using hle.trans hb.le

#print axioms Moving.moment_bound

end
end Landau.Sharp
