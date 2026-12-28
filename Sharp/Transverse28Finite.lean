module
public import Sharp.Transverse28
public import Sharp.LinearUnique28
public import Sharp.AlignPlane28

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {f : Space d → ℝ}

/-- The diagonal covariance condition for a similarity acting on a prescribed
diffusion matrix.  It says exactly that the matrix `diag M` is unchanged by
the orthogonal coordinate transform represented by `P`. -/
def PreservesDiagonalCovariance (P : Similarity d) (M : Fin d → ℝ) : Prop :=
  ∀ a b, ∑ i, M i * (P.entry a i * P.entry b i) =
    if a = b then M a else 0

/-- Any orthogonal similarity fixing the distinguished axis preserves a
diagonal covariance that is constant on the transverse coordinates. -/
theorem preservesDiagonalCovariance_axis (P : Similarity d)
    (hfactor : P.factor = 1) (axis : Fin d)
    (hfix : P.L (e axis) = e axis) (mAxis mCold : ℝ) (M : Fin d → ℝ)
    (hM : ∀ i, M i = if i = axis then mAxis else mCold) :
    PreservesDiagonalCovariance P M := by
  intro a b
  have hrow := P.rows a b
  rw [hfactor] at hrow
  have hpa : P.entry a axis = if a = axis then (1:ℝ) else 0 := by
    change P.L (e axis) a = _
    rw [hfix]
    simp [e,eq_comm]
  have hpb : P.entry b axis = if b = axis then (1:ℝ) else 0 := by
    change P.L (e axis) b = _
    rw [hfix]
    simp [e,eq_comm]
  have hdecomp (i : Fin d) :
      M i = mCold + (if i = axis then mAxis-mCold else 0) := by
    rw [hM i]
    by_cases hi : i=axis <;> simp [hi]
  calc
    (∑ i, M i * (P.entry a i * P.entry b i)) =
        ∑ i, (mCold + (if i=axis then mAxis-mCold else 0)) *
          (P.entry a i * P.entry b i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hdecomp i]
    _ = mCold * (∑ i, P.entry a i * P.entry b i) +
          (mAxis-mCold) * (P.entry a axis * P.entry b axis) := by
            simp_rw [add_mul]
            rw [Finset.sum_add_distrib,← Finset.mul_sum]
            simp only [ite_mul,zero_mul,Finset.sum_ite_eq',
              Finset.mem_univ,ite_true]
    _ = if a=b then M a else 0 := by
          rw [hrow,hpa,hpb]
          by_cases ha : a=axis <;> by_cases hb : b=axis <;>
            by_cases hab : a=b <;> simp_all

private theorem similarityImage_secondIntegral (P : Similarity d)
    (hfactor : P.factor = 1) (hoffset : P.offset = 0)
    (μ : Measure (Space d)) :
    (∫ y, r2 y ∂P.image 1 μ) = ∫ x, r2 x ∂μ := by
  rw [P.image_integral zero_lt_one μ r2]
  have hnorm (x : Space d) : r2 (P.act x) = r2 x := by
    calc
      r2 (P.act x) = r2 (P.L x) := by simp [Similarity.act,hoffset]
      _ = P.factor*r2 x := P.square x
      _ = r2 x := by rw [hfactor]; ring
  have hfun : (fun x => r2 (P.act x)) = r2 := funext hnorm
  rw [hfun,one_mul]

private theorem diagonal_hessian_push {M : Fin d → ℝ} (P : Similarity d)
    (hcov : PreservesDiagonalCovariance P M) (hf : ContDiff ℝ ∞ f)
    (x : Space d) :
    (∑ i, M i * D i (D i (f ∘ P.act)) x) =
      ∑ a, M a * D a (D a f) (P.act x) := by
  simp_rw [fun i => P.DD_act i i x hf]
  calc
    (∑ i, M i * ∑ b, ∑ a,
        P.entry b i * (P.entry a i * D a (D b f) (P.act x))) =
      ∑ b, ∑ a, ∑ i, M i *
        (P.entry b i * (P.entry a i * D a (D b f) (P.act x))) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b hb
          rw [Finset.sum_comm]
    _ = ∑ b, ∑ a,
        (∑ i, M i * (P.entry b i * P.entry a i)) *
          D a (D b f) (P.act x) := by
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro a ha
          calc
            (∑ i, M i * (P.entry b i * (P.entry a i * D a (D b f) (P.act x)))) =
                ∑ i, (M i * (P.entry b i * P.entry a i)) *
                  D a (D b f) (P.act x) := by
                    apply Finset.sum_congr rfl
                    intro i hi
                    ring
            _ = (∑ i, M i * (P.entry b i * P.entry a i)) *
                  D a (D b f) (P.act x) := by rw [Finset.sum_mul]
    _ = ∑ b, ∑ a,
        (if b = a then M b else 0) * D a (D b f) (P.act x) := by
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro a ha
          rw [hcov b a]
    _ = ∑ a, M a * D a (D a f) (P.act x) := by
          apply Finset.sum_congr rfl
          intro b hb
          rw [Finset.sum_eq_single b]
          · simp
          · intro a ha hab
            simp [hab.symm]
          · simp

private theorem backward_expansion_split (hd : 2 ≤ d) (M : Fin d → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    Landau.Velocity.backward M f x =
      (∑ i, ∑ j, tensor x i j * D i (D j f) x) +
        (∑ i, M i * D i (D i f) x) -
        2 * ∑ i, x i * D i f x := by
  rw [Landau.Velocity.backward_expansion (M:=M) (φ:=f) (v:=x) hd hf]
  simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem backward_similarity_intertwine {M : Fin d → ℝ}
    (hd : 2 ≤ d) (P : Similarity d) (hoffset : P.offset = 0)
    (hcov : PreservesDiagonalCovariance P M)
    (hf : ContDiff ℝ ∞ f) (x : Space d) :
    Landau.Velocity.backward M (f ∘ P.act) x =
      Landau.Velocity.backward M f (P.act x) := by
  rw [backward_expansion_split hd M (hf.comp P.smooth) x,
    backward_expansion_split hd M hf (P.act x)]
  have htensor := P.hessian x 0 hf
  have hdrift := P.drift x 0 hf
  have hzero : P.act 0 = 0 := by simp [Similarity.act,hoffset]
  have htensor' :
      (∑ i, ∑ j, tensor x i j * D i (D j (f ∘ P.act)) x) =
        ∑ i, ∑ j, tensor (P.act x) i j * D i (D j f) (P.act x) := by
    simpa [hzero,Similarity.act,hoffset] using htensor
  have hdrift' :
      (∑ i, x i * D i (f ∘ P.act) x) =
        ∑ i, P.act x i * D i f (P.act x) := by
    simpa [hzero,Similarity.act,hoffset] using hdrift
  rw [htensor',diagonal_hessian_push P hcov hf x,hdrift']

theorem LinearLaw.similarityImage_of_covariance
    {M : ℝ → Fin d → ℝ} {ν : Curve d} (h : LinearLaw M ν)
    (P : Similarity d) (hfactor : P.factor = 1) (hoffset : P.offset = 0)
    (hcov : ∀ t, PreservesDiagonalCovariance P (M t)) :
    LinearLaw M (similarityImageCurve P ν) :=
  Landau.Sharp.LinearLaw.similarityImage h P hfactor hoffset (fun t φ hφ =>
    funext fun x => backward_similarity_intertwine (f:=φ) h.dim P hoffset
      (hcov t) hφ x)

theorem LinearLaw.similarityImage_axis
    {M : ℝ → Fin d → ℝ} {ν : Curve d} (h : LinearLaw M ν)
    (P : Similarity d) (hfactor : P.factor = 1) (hoffset : P.offset = 0)
    (axis : Fin d) (hfix : P.L (e axis) = e axis)
    (mAxis mCold : ℝ → ℝ)
    (hM : ∀ t i, M t i = if i = axis then mAxis t else mCold t) :
    LinearLaw M (similarityImageCurve P ν) := by
  apply LinearLaw.similarityImage_of_covariance h P hfactor hoffset
  intro t
  exact preservesDiagonalCovariance_axis P hfactor axis hfix
    (mAxis t) (mCold t) (M t) (hM t)

theorem similarityImage_dirac_axis (P : Similarity d)
    (axis : Fin d) (a : ℝ) (hoffset : P.offset = 0)
    (hfix : P.L (e axis) = e axis) :
    P.image 1 (Measure.dirac (a • e axis)) = Measure.dirac (a • e axis) := by
  have hpoint : P.act (a • e axis) = a • e axis := by
    simp [Similarity.act,hoffset,hfix]
  unfold Similarity.image
  rw [Measure.map_dirac,hpoint]
  simp

theorem alignTurn_fix_axis (axis j : Fin d) (w : Space d)
    (hwj : w j = 0) (hwaxis : w axis = 0) (hja : j ≠ axis) (b : ℝ) :
    Align.turn j w hwj b (e axis) = e axis := by
  have hdotBasis : vdot (e j) (e axis) = 0 := by
    simp [vdot,e,hja]
  have hdotW : vdot w (e axis) = 0 := by
    rw [vdot_basis]
    exact hwaxis
  have hdotNormal : vdot (Align.normal j w b) (e axis) = 0 := by
    calc
      vdot (Align.normal j w b) (e axis) =
          vdot (e axis) (e j + b • w) := by
            rw [Align.normal,Align.dot_swap]
      _ = vdot (e axis) (e j) + vdot (e axis) (b • w) :=
            Align.dot_sum _ _ _
      _ = e j axis + b*w axis := by
            rw [Align.dot_scale,vdot_basis_left,vdot_basis_left]
      _ = 0 := by simp [e,hja,hwaxis]
  rw [Align.turn_apply]
  simp [Align.reflect,hdotBasis,hdotNormal]

def alignTurnSimilarity (j : Fin d) (w : Space d) (hwj : w j = 0) (b : ℝ) :
    Similarity d :=
  Align.Orthogonal.sim (Align.turn_orthogonal (j:=j) (w:=w) hwj b)

theorem alignTurnSimilarity_factor (j : Fin d) (w : Space d)
    (hwj : w j = 0) (b : ℝ) :
    (alignTurnSimilarity j w hwj b).factor = 1 := rfl

theorem alignTurnSimilarity_offset (j : Fin d) (w : Space d)
    (hwj : w j = 0) (b : ℝ) :
    (alignTurnSimilarity j w hwj b).offset = 0 := rfl

theorem alignTurnSimilarity_fix_axis (axis j : Fin d) (w : Space d)
    (hwj : w j = 0) (hwaxis : w axis = 0) (hja : j ≠ axis) (b : ℝ) :
    (alignTurnSimilarity j w hwj b).L (e axis) = e axis := by
  change Align.turn j w hwj b (e axis) = e axis
  exact alignTurn_fix_axis axis j w hwj hwaxis hja b

namespace CommonLinear

theorem axis_fixed_law_invariant {M : ℝ → Fin d → ℝ} {ν : Curve d}
    (h : LinearLaw M ν) (P : Similarity d)
    (hfactor : P.factor = 1) (hoffset : P.offset = 0)
    (axis : Fin d) (hfix : P.L (e axis) = e axis)
    (mAxis mCold : ℝ → ℝ)
    (hM : ∀ t i, M t i = if i = axis then mAxis t else mCold t)
    (a : ℝ) (h₀ : ν 0 = Measure.dirac (a • e axis))
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0))
    (ha : ∀ t, 0 ≤ t → Allowed (M t)) (t : ℝ) (ht : 0 ≤ t) :
    ν t = P.image 1 (ν t) := by
  have hrot := LinearLaw.similarityImage_axis h P hfactor hoffset axis hfix mAxis mCold hM
  have hinit : ν 0 = similarityImageCurve P ν 0 := by
    rw [similarityImageCurve,h₀,similarityImage_dirac_axis P axis a hoffset hfix]
  have heq := CommonLinear.unique h hrot hm ha hinit ht
  simpa [similarityImageCurve] using heq

theorem alignTurn_law_invariant {M : ℝ → Fin d → ℝ} {ν : Curve d}
    (h : LinearLaw M ν) (axis j : Fin d) (w : Space d)
    (hwj : w j = 0) (hwaxis : w axis = 0) (hja : j ≠ axis) (b : ℝ)
    (mAxis mCold : ℝ → ℝ)
    (hM : ∀ t i, M t i = if i = axis then mAxis t else mCold t)
    (a : ℝ) (h₀ : ν 0 = Measure.dirac (a • e axis))
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0))
    (ha : ∀ t, 0 ≤ t → Allowed (M t)) (t : ℝ) (ht : 0 ≤ t) :
    ν t = (alignTurnSimilarity j w hwj b).image 1 (ν t) := by
  exact axis_fixed_law_invariant h (alignTurnSimilarity j w hwj b)
    (alignTurnSimilarity_factor j w hwj b)
    (alignTurnSimilarity_offset j w hwj b) axis
    (alignTurnSimilarity_fix_axis axis j w hwj hwaxis hja b)
    mAxis mCold hM a h₀ hm ha t ht

#print axioms preservesDiagonalCovariance_axis
#print axioms backward_similarity_intertwine
#print axioms LinearLaw.similarityImage_of_covariance
#print axioms LinearLaw.similarityImage_axis
#print axioms CommonLinear.axis_fixed_law_invariant
#print axioms CommonLinear.alignTurn_law_invariant

end CommonLinear

end
end Landau.Sharp
