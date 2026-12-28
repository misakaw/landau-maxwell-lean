module
public import Sharp.PeakAugment28
public import Sharp.TagSupport
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Peak

open Landau.Velocity.Atom Landau.Dynamics

variable {m : ℕ} {A : Cloud (Fin m) d}


variable {ι : Type} [Fintype ι] {p : ι → ℝ} {z : ι → Space d} {x : Point m d}

theorem positive_label {k : ι} (h : 0 < p k) (z : ι → Space d) :
    atomic p z {z k} ≠ 0 := by
  rw [atomic,← Measure.sum_fintype,Measure.sum_apply _ (measurableSet_singleton _),tsum_fintype]
  refine ne_of_gt (lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i =>
    (ENNReal.ofReal (p i) • Measure.dirac (z i)) {z k}) (fun _ _ => bot_le) (Finset.mem_univ k)))
  simpa only [smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_singleton _),mul_one]
    using ENNReal.ofReal_pos.mpr h

theorem atomic_support (p : ι → ℝ) (z : ι → Space d) :
    ∀ᵐ v ∂atomic p z, v ∈ Set.range z := by
  rw [atomic,← Measure.sum_fintype,Measure.ae_sum_iff]
  intro k
  apply Measure.ae_smul_measure
  exact (ae_dirac_iff (p := fun v => v ∈ Set.range z)
    (Set.finite_range z).measurableSet).mpr (Set.mem_range_self k)

theorem cover_atoms (hp : IsProbabilityMeasure μ) {S : Finset (Space d)}
    (hs : ∀ᵐ y ∂μ, y ∈ S) (w : Fin m → Space d) (hw : ∀ k, w k ∈ S ∧ μ {w k} ≠ 0) :
    ∃ s : Finset (Space d), ∃ A : Cloud (↥s) d, A.start = μ ∧ ∀ k, ∃ j, A.z j = w k := by
  classical
  let s := S.filter fun x => μ {x} ≠ 0
  have he := Measure.ae_mem_finset_iff.mp hs
  have hs' : μ = ∑ x ∈ s, μ {x} • Measure.dirac x := by
    refine he.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro x hx hy
    have h0 : μ {x} = 0 := by
      by_contra hne
      exact hy (Finset.mem_filter.mpr ⟨hx,hne⟩)
    rw [h0,zero_smul]
  have ht : μ = ∑ x : ↥s, μ {x.val} • Measure.dirac x.val := by
    refine hs'.trans ?_
    exact Finset.sum_subtype s (p := fun x => x ∈ s) (fun _ => Iff.rfl)
      (fun x => μ {x} • Measure.dirac x)
  have hm : (∑ x : ↥s, μ {x.val}) = 1 := by
    have hu := congrArg (fun ρ : Measure (Space d) => ρ Set.univ) ht
    rw [measure_univ,← Measure.sum_fintype,Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype] at hu
    simpa only [smul_apply,measure_univ,smul_eq_mul,mul_one] using hu.symm
  let A : Cloud (↥s) d := {
    z := fun x => x.val
    p := fun x => (μ {x.val}).toReal
    distinct := Subtype.val_injective
    positive := fun x => ENNReal.toReal_pos (Finset.mem_filter.mp x.property).2
      (measure_ne_top _ _)
    total := by
      rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),hm,ENNReal.toReal_one] }
  refine ⟨s,A,?_,fun k => ⟨⟨w k,Finset.mem_filter.mpr (hw k)⟩,rfl⟩⟩
  refine Eq.trans ?_ ht.symm
  unfold A Cloud.start Cloud.combine
  simp only [ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem aug_label (hx : Valid x) (k : Fin m) :
    ∃ j, 0 < augWeight x j ∧ augLabel x j = label x k := by
  rcases (hx.nonneg k).eq_or_lt with h|h
  · exact ⟨Sum.inr (Sum.inl ()),by norm_num [augWeight],by simp [augLabel,label,← h]⟩
  · exact ⟨Sum.inl k,div_pos h (by norm_num),rfl⟩

/-- All visible starting points, including zero labels, may be studied
as tagged branches of one larger normalized finite flow. -/
theorem envelope (hx : Valid x) :
    ∃ s : Finset (Space d), ∃ A : Cloud (↥s) d, Standard A.start ∧
      (∀ i, diagonal A.start i = temp x i) ∧ ∀ k, ∃ j, A.z j = label x k := by
  classical
  let S := (Set.finite_range (augLabel x)).toFinset
  have he : ∀ᵐ v ∂augmented x, v ∈ S := by
    simpa only [S,augmented,Set.Finite.mem_toFinset] using atomic_support (augWeight x) (augLabel x)
  have hw (k : Fin m) : label x k ∈ S ∧ augmented x {label x k} ≠ 0 := by
    obtain ⟨j,hj,hz⟩ := aug_label hx k
    rw [← hz]
    exact ⟨by simp only [S,Set.Finite.mem_toFinset]; exact Set.mem_range_self j,positive_label hj _⟩
  obtain ⟨s,A,ha,hb⟩ := cover_atoms (aug_standard hx).prob he (label x) hw
  exact ⟨s,A,ha.symm ▸ aug_standard hx,fun i => by rw [ha,aug_temp hx],hb⟩

#print axioms envelope

end Peak

end
end Landau.Sharp
