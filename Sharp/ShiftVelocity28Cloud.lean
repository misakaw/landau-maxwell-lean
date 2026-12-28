module
public import Sharp.ShiftVelocity28
public import Sharp.ScaleCov28
public import Sharp.ShiftCloud28
public import Sharp.TagThreshold
public import Sharp.TagCombine
public import Sharp.TagProduction

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
open Landau.Velocity.Atom
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {d : ℕ} {t : ℝ}

namespace Shift

variable [NeZero d] {ι : Type*} [Fintype ι]

/-- The derivative of the cloud entropy in the transverse label direction is
the negative common-realization tangent pairing. -/
theorem cloud_dilation_score (E : Experiment d) (A : Cloud ι d)
    (hd : 2 ≤ d) (hs : Standard A.start) (ht : 0 < t) (ht' : t ≤ 1/2)
    (j : Fin d) :
    deriv (cloudEnergy A j t) 1 =
      -tangentPair (E.P.prod A.start)
        (tagSystem A (clockPosition E A.start t) (tagLogKernel A 0 t))
        (sideResponse E A.start j t) := by
  let u : ι → Space d → ℝ := tagLogKernel A 0 t
  let W : World d → Space d := sideResponse E A.start j t
  have hfamily : TagFamily E A (clockPosition E A.start t) u := by
    intro k
    refine ⟨tagFields_of_prepared (tag_prepared hd hs
      ⟨le_rfl, zero_le_one, hs.diffusivity_nonneg hd⟩ ht k).1, ?_⟩
    have hheat := CommonLinear.heat hd hs
      ⟨le_rfl, zero_le_one, hs.diffusivity_nonneg hd⟩ (A.z k) zero_lt_one ht
    change MeasurePreserving (clockPosition E A.start t) (A.atAtom E k)
      (law (logMix (tagResidualCurve A.start 0 (A.z k) t) 1 (bandClock d 0 t)))
    rw [← hheat]
    exact clock_conditional E hd hs ht k
  have hresp (k : ι) (i : Fin d) :
      MemLp (fun p : World d => W p i) 2 (A.atAtom E k) := by
    let z := A.z k
    have hm : MeasurePreserving Prod.fst (A.atAtom E k) E.P := by
      refine ⟨measurable_fst, ?_⟩
      rw [A.atAtom_eq E k, Measure.map_map measurable_fst (by fun_prop)]
      exact Measure.map_id
    have hfixed := fixed_side_response_mem E hd hs (off j z) t ht i
    have hbase0 := hfixed.comp_measurePreserving hm
    have heq : (fun p : World d => W p i) =ᵐ[A.atAtom E k]
        ((fun q : Records d => (clockPosition E A.start t (q,off j z) -
          clockPosition E A.start t (q,0)) i) ∘ Prod.fst) := by
      filter_upwards [tag_atom_ae E A k] with p hp
      change (clockPosition E A.start t (p.1, off j p.2) -
        clockPosition E A.start t (p.1,0)) i =
        (fun q : Records d => (clockPosition E A.start t (q,off j z) -
          clockPosition E A.start t (q,0)) i) p.1
      have hpz : p.2 = z := by simpa [z] using hp
      rw [hpz]
    exact (memLp_congr_ae heq).2 hbase0
  have hvel := hfamily.velocity (V := W) hresp
  have hterm (k : ι) :
      tangentPair (A.atAtom E k) (tagScore (clockPosition E A.start t) (u k)) W =
      -workPair E.P (u k)
        (clockRay E A.start t ((A.z k) j • e j) (off j (A.z k)) 1)
        (clockRayVelocity E A.start t (off j (A.z k))) := by
    let z := A.z k
    let X : Records d → Space d :=
      clockRay E A.start t (z j • e j) (off j z) 1
    let V : Records d → Space d := clockRayVelocity E A.start t (off j z)
    have hm : MeasurePreserving (fun q : Records d => (q,z)) E.P (A.atAtom E k) := by
      refine ⟨measurable_id.prodMk measurable_const, ?_⟩
      exact (A.atAtom_eq E k).symm
    change (∑ i, ∫ p, tagScore (clockPosition E A.start t) (u k) (.inl i) p * W p i
      ∂A.atAtom E k) =
      -(∑ i, ∫ q, D i (u k) (X q) * V q i ∂E.P)
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hmean : Mean (A.atAtom E k)
        (∫ p, tagScore (clockPosition E A.start t) (u k) (.inl i) p * W p i ∂A.atAtom E k)
        (fun p => tagScore (clockPosition E A.start t) (u k) (.inl i) p * W p i) :=
      ⟨(hfamily k).1.mem (hfamily k).2 (.inl i) |>.integrable_mul (hresp k i), rfl⟩
    have hval := (hmean.preserving hm).value
    calc
      (∫ p, tagScore (clockPosition E A.start t) (u k) (.inl i) p * W p i ∂A.atAtom E k) =
          ∫ q, tagScore (clockPosition E A.start t) (u k) (.inl i) (q,z) * W (q,z) i ∂E.P :=
        hval.symm
      _ = -(∫ q, D i (u k) (X q) * V q i ∂E.P) := by
        have hz : z j • e j + off j z = z := by simp [off]
        rw [← integral_neg]
        apply integral_congr_ae
        apply ae_of_all
        intro q
        dsimp [tagScore, X, V, W, sideResponse, clockRay, clockRayVelocity]
        simp only [one_smul]
        rw [hz]
        rw [show Landau.Velocity.X (.inl i) (u k)
          (clockPosition E A.start t (q,z)) =
          D i (u k) (clockPosition E A.start t (q,z)) by rfl]
        ring
  have hderiv_k (k : ι) : HasDerivAt (dilation A.start j t (A.z k))
      (workPair E.P (u k)
        (clockRay E A.start t ((A.z k) j • e j) (off j (A.z k)) 1)
        (clockRayVelocity E A.start t (off j (A.z k)))) 1 := by
    have hdif := Shift.dilation_diff (s := (1:ℝ)) hd hs ht ht' j (A.z k)
      (show (0:ℝ) ≤ 1 by norm_num)
    have hhas := hdif.hasDerivAt
    have hscore : deriv (dilation A.start j t (A.z k)) 1 =
      workPair E.P (u k)
        (clockRay E A.start t ((A.z k) j • e j) (off j (A.z k)) 1)
        (clockRayVelocity E A.start t (off j (A.z k))) := by
      have hh := dilation_score E hd hs ht ht' (A.z k) j 1 (by norm_num)
      have hz : (A.z k) j • e j + off j (A.z k) = A.z k := by simp [off]
      have hz' : (A.z k) j • e j + (1:ℝ) • off j (A.z k) = A.z k := by
        simpa using hz
      rw [hz'] at hh
      simpa [u, tagLogKernel] using hh
    rw [hscore] at hhas
    exact hhas
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun k _ =>
    (hderiv_k k).const_mul (A.p k))
  have hde : deriv (cloudEnergy A j t) 1 =
      ∑ k : ι, A.p k * workPair E.P (u k)
        (clockRay E A.start t ((A.z k) j • e j) (off j (A.z k)) 1)
        (clockRayVelocity E A.start t (off j (A.z k))) := by
    rw [← hsum.deriv]
    rfl
  rw [hde]
  have hterm' (k : ι) :
      workPair E.P (u k)
        (clockRay E A.start t ((A.z k) j • e j) (off j (A.z k)) 1)
        (clockRayVelocity E A.start t (off j (A.z k))) =
      -tangentPair (A.atAtom E k) (tagScore (clockPosition E A.start t) (u k)) W := by
    linarith only [hterm k]
  calc
    _ = -(∑ k, A.p k * tangentPair (A.atAtom E k)
        (tagScore (clockPosition E A.start t) (u k)) W) := by
      simp_rw [hterm']
      simp_rw [mul_neg]
      rw [Finset.sum_neg_distrib]
    _ = -tangentPair (E.P.prod A.start)
        (tagSystem A (clockPosition E A.start t) (tagLogKernel A 0 t))
        (sideResponse E A.start j t) := by
      rw [← hvel]

end Shift
end
end Landau.Sharp
