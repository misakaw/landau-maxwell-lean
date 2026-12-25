module
public import Sharp.CoordinateSource

@[expose] public section
namespace Landau.Velocity.Regular
open MeasureTheory Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option linter.style.haveILetI false

variable {d : ℕ} {u : Space d → ℝ}

/-- Pointwise commutator expansion of the coordinate rotational source.
It is expressed only through first derivatives of the rotation and score. -/
theorem coordinate_rotation_defect_pointwise (hu : ContDiff ℝ ∞ u)
    (i k l : Fin d) (hkl : k ≠ l) (x : Space d) :
    coordinateRotationDefect u i k l x =
      D i u x *
        ((if i = k then 2 * rot k l (D l u) x - D k u x else 0) -
         (if i = l then 2 * rot k l (D k u) x + D l u x else 0)) +
      2 * D i u x * rot k l u x *
        ((if i = k then D l u x else 0) - (if i = l then D k u x else 0)) -
      (rot k l (D i u) x)^2 := by
  have hcomm : D i (rot k l u) x - rot k l (D i u) x =
      (if i = k then D l u x else 0) - (if i = l then D k u x else 0) := by
    rw [D_rot k l i x hu]
    simp only [ite_mul, one_mul, zero_mul]
    ring
  have hspinL : D l (rot k l u) x = rot k l (D l u) x - D k u x := by
    have h := spin_D k l l hu x
    simp [Ne.symm hkl] at h
    linarith
  have hspinK : D k (rot k l u) x = rot k l (D k u) x + D l u x := by
    have h := spin_D k l k hu x
    simp [hkl] at h
    linarith
  have hdouble : D i (rot k l (rot k l u)) x -
      rot k l (rot k l (D i u)) x =
      (if i = k then 2 * rot k l (D l u) x - D k u x else 0) -
      (if i = l then 2 * rot k l (D k u) x + D l u x else 0) := by
    have h := spin_shift_comm k l i x hu
    rw [hspinL, hspinK] at h
    by_cases hik : i = k
    · subst i
      simp [hkl] at h ⊢
      linarith
    · by_cases hil : i = l
      · subst i
        simp [Ne.symm hkl] at h ⊢
        linarith
      · simp [hik, hil] at h ⊢
        linarith
  unfold coordinateRotationDefect coordinateChannelDefect
  simp only [X, direction, Direction.act]
  rw [hdouble, hcomm]

/-- The axis case of the integrated source. The cancellation is the
rotation integration-by-parts identity `cross_spin` from `Regular`. -/
theorem coordinate_rotation_defect_axis (h : Regular u) [IsProbabilityMeasure (law u)]
    (i j : Fin d) (hij : i ≠ j) :
    Mean (law u) (info u j - info u i - planeGradient u i j i)
      (coordinateRotationDefect u i i j) := by
  let p : Space d → ℝ := D i u
  let b : Space d → ℝ := D j u
  let q : Space d → ℝ := rot i j u
  let a : Space d → ℝ := D i q
  have hpi : MemLp p 2 (law u) := h.score i
  have hbj : MemLp b 2 (law u) := h.score j
  have ha : MemLp a 2 (law u) := h.grad i j i
  have hb : MemLp (D j q) 2 (law u) := h.grad i j j
  have hq : MemLp q 2 (law u) := h.spin i j
  have hpb : MemLp (fun x => p x * b x) 2 (law u) := h.pp i j
  have hmeansq_i : Mean (law u) (info u i) (fun x => p x ^ 2) := by
    simpa [p, info, energy, bracket] using mean_energy (h.score i)
  have hmeansq_j : Mean (law u) (info u j) (fun x => b x ^ 2) := by
    simpa [b, info, energy, bracket] using mean_energy (h.score j)
  have hmeansq_a : Mean (law u) (energy u a) (fun x => a x ^ 2) := by
    simpa [energy, bracket] using mean_energy ha
  have hmean_pDjq : Mean (law u) (bracket u p (D j q))
      (fun x => p x * D j q x) := mean_pair hpi hb
  have hmean_pbq : Mean (law u) (bracket u q (fun x => p x * b x))
      (fun x => q x * (p x * b x)) := mean_pair hq hpb
  have hmean_ab : Mean (law u) (bracket u a b) (fun x => a x * b x) :=
    mean_pair ha hbj
  have hm : Mean (law u)
      (info u i + 2 * bracket u p (D j q) + 2 * bracket u q (fun x => p x * b x) -
        energy u a + 2 * bracket u a b - info u j)
      (fun x => p x ^ 2 + 2 * (p x * D j q x) + 2 * (q x * (p x * b x)) -
        a x ^ 2 + 2 * (a x * b x) - b x ^ 2) := by
    exact (((((hmeansq_i.add (hmean_pDjq.scale 2)).add (hmean_pbq.scale 2)).sub
      hmeansq_a).add (hmean_ab.scale 2)).sub hmeansq_j)
  have hcross := h.cross_spin i j
  rw [bracket_comm u b a] at hcross
  have hvalue :
      info u i + 2 * bracket u p (D j q) + 2 * bracket u q (fun x => p x * b x) -
        energy u a + 2 * bracket u a b - info u j =
      info u j - info u i - energy u a := by
    dsimp [p, b, q, a] at hcross
    linear_combination 2 * hcross
  have hm' := hm.change_value hvalue
  have hpoint (x : Space d) : coordinateRotationDefect u i i j x =
      p x ^ 2 + 2 * (p x * D j q x) + 2 * (q x * (p x * b x)) -
        a x ^ 2 + 2 * (a x * b x) - b x ^ 2 := by
    have hpi' : rot i j (D i u) x = a x - b x := by
      have h := spin_D i j i h.smooth x
      simp [hij] at h
      linarith
    have hpb' : rot i j (D j u) x = D j q x + p x := by
      have h := spin_D i j j h.smooth x
      simp [Ne.symm hij] at h
      linarith
    have hpt := coordinate_rotation_defect_pointwise h.smooth i i j hij x
    simp [hij] at hpt
    rw [hpi', hpb'] at hpt
    dsimp [p, b, q, a]
    nlinarith [hpt]
  refine ⟨hm'.integrable.congr (ae_of_all _ fun x => (hpoint x).symm), ?_⟩
  calc
    ∫ x, coordinateRotationDefect u i i j x ∂law u =
        ∫ x, (p x ^ 2 + 2 * (p x * D j q x) + 2 * (q x * (p x * b x)) -
          a x ^ 2 + 2 * (a x * b x) - b x ^ 2) ∂law u :=
      integral_congr_ae (ae_of_all _ hpoint)
    _ = info u j - info u i - energy u a := hm'.value
    _ = info u j - info u i - planeGradient u i j i := by
      simp [a, q, planeGradient]
private theorem coordinate_rotation_defect_flip (hu : ContDiff ℝ ∞ u)
    (i k l : Fin d) (x : Space d) :
    coordinateRotationDefect u i k l x = coordinateRotationDefect u i l k x := by
  have hflip (f : Space d → ℝ) : rot l k f = fun y => -rot k l f y := rot_flip k l f
  have hdouble (f : Space d → ℝ) (hf : ContDiff ℝ ∞ f) :
      rot l k (rot l k f) = rot k l (rot k l f) := by
    funext y
    rw [hflip f]
    have hneg : (fun z => -rot k l f z) = (fun z => (-1 : ℝ) * rot k l f z) := by
      funext z
      ring
    rw [hneg]
    rw [rot_const_mul l k y (-1) (smooth_rot k l hf), hflip (rot k l f)]
    ring
  have hDflip : D i (rot l k u) x = -D i (rot k l u) x := by
    have heq := congrArg (fun f : Space d → ℝ => D i f x) (hflip u)
    rw [D_neg] at heq
    exact heq
  have hscoreflip : rot l k (D i u) x = -rot k l (D i u) x := congrFun (hflip (D i u)) x
  have hdoubleU := hdouble u hu
  have hdoubleScore := hdouble (D i u) (smooth_D i hu)
  unfold coordinateRotationDefect coordinateChannelDefect
  simp only [X, direction, Direction.act]
  rw [← hdoubleU, ← hdoubleScore, hDflip, hscoreflip, hflip u]
  ring

/-- Integrated local source identity for every coordinate and rotation pair. -/
theorem coordinate_rotation_defect_mean (h : Regular u) [IsProbabilityMeasure (law u)]
    (i k l : Fin d) :
    Mean (law u)
      ((if i = k then info u l - info u i else 0) +
       (if i = l then info u k - info u i else 0) - planeGradient u k l i)
      (coordinateRotationDefect u i k l) := by
  by_cases hkl : k = l
  · subst l
    have hzero : coordinateRotationDefect u i k k = fun _ => 0 := by
      funext x
      simp [coordinateRotationDefect, coordinateChannelDefect, X, direction, Direction.act,
        same_rot, rot, D]
    have hi : Integrable (coordinateRotationDefect u i k k) (law u) := by
      rw [hzero]
      exact integrable_const 0
    refine ⟨hi, ?_⟩
    calc
      ∫ x, coordinateRotationDefect u i k k x ∂law u = ∫ _ : Space d, (0 : ℝ) ∂law u :=
        integral_congr_ae (ae_of_all _ (fun x => congrFun hzero x))
      _ = 0 := by simp
      _ = (if i = k then info u k - info u i else 0) +
            (if i = k then info u k - info u i else 0) - planeGradient u k k i := by
        by_cases hik : i = k <;> simp [planeGradient, same_rot, energy, bracket, D, hik]
  · by_cases hik : i = k
    · subst i
      simpa using coordinate_rotation_defect_axis h k l hkl
    · by_cases hil : i = l
      · subst i
        have hbase := coordinate_rotation_defect_axis h l k (Ne.symm hkl)
        have hfn : coordinateRotationDefect u l k l = coordinateRotationDefect u l l k := by
          funext x
          exact coordinate_rotation_defect_flip h.smooth l k l x
        have hplane : planeGradient u l k l = planeGradient u k l l := by
          exact (grad_flip u l k l).symm
        refine ⟨hbase.integrable.congr (ae_of_all _ fun x => congrFun hfn.symm x), ?_⟩
        calc
          ∫ x, coordinateRotationDefect u l k l x ∂law u =
              ∫ x, coordinateRotationDefect u l l k x ∂law u :=
            integral_congr_ae (ae_of_all _ fun x => congrFun hfn x)
          _ = info u k - info u l - planeGradient u l k l := hbase.value
          _ = (if l = k then info u l - info u l else 0) +
              (if l = l then info u k - info u l else 0) - planeGradient u k l l := by
            simp [hplane]
      · have ha : Mean (law u) (-planeGradient u k l i)
          (fun x => -(D i (rot k l u) x)^2) := by
            simpa [planeGradient, energy, bracket] using
              (mean_energy (h.grad k l i)).scale (-1)
        have hpt (x : Space d) : coordinateRotationDefect u i k l x =
            -(D i (rot k l u) x)^2 := by
          have hcomm : D i (rot k l u) x = rot k l (D i u) x := by
            rw [D_rot k l i x h.smooth]
            simp [hik, hil]
          rw [coordinate_rotation_defect_pointwise h.smooth i k l hkl x]
          rw [← hcomm]
          simp [hik, hil]
        refine ⟨ha.integrable.congr (ae_of_all _ fun x => (hpt x).symm), ?_⟩
        calc
          ∫ x, coordinateRotationDefect u i k l x ∂law u =
              ∫ x, -(D i (rot k l u) x)^2 ∂law u :=
            integral_congr_ae (ae_of_all _ hpt)
          _ = -planeGradient u k l i := ha.value
          _ = (if i = k then info u l - info u i else 0) +
              (if i = l then info u k - info u i else 0) - planeGradient u k l i := by
            simp [hik, hil]
end
end Landau.Velocity.Regular
