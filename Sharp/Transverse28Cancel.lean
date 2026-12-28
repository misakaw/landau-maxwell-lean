module
public import Sharp.Transverse28Finite

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Angular MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {d : ℕ}

theorem ek_j_zero {j k : Fin d} (hjk : j ≠ k) : (e k) j = 0 := by
  simp [e,Ne.symm hjk]

private theorem turn_ek_normal_sq (j k : Fin d) (hjk : j ≠ k) (b : ℝ) :
    r2 (Align.normal j (e k) b) = 1+b^2 := by
  rw [Align.normal_sq (ek_j_zero hjk) b]
  simp [r2,e]

private theorem reflect_ej_apply (j : Fin d) (x : Space d) (l : Fin d) :
    Align.reflect (e j) x l = if l=j then -x j else x l := by
  unfold Align.reflect
  have hd := vdot_basis_left x j
  have hr : r2 (e j) = 1 := by simp [r2,e]
  rw [hd,hr]
  by_cases hl : l=j
  · subst l
    simp [e]
    ring
  · simp [e,hl,Ne.symm hl]

private theorem turn_ek_coord (j k : Fin d) (hjk : j ≠ k) (b : ℝ)
    (x : Space d) (l : Fin d) :
    Align.turn j (e k) (ek_j_zero hjk) b x l =
      if l=j then ((1-b^2)/(1+b^2))*x j - (2*b/(1+b^2))*x k
      else if l=k then (2*b/(1+b^2))*x j + ((1-b^2)/(1+b^2))*x k
      else x l := by
  have h := ek_j_zero hjk
  have hfirst : Align.reflect (e j) x = fun q => if q=j then -x j else x q := by
    funext q
    exact reflect_ej_apply j x q
  have hdot : vdot (Align.normal j (e k) b) (Align.reflect (e j) x) =
      -x j+b*x k := by
    rw [Align.dot_swap,Align.normal,Align.dot_sum,Align.dot_scale,
      vdot_basis,vdot_basis,hfirst]
    simp [Ne.symm hjk]
  have hnormal_j : Align.normal j (e k) b j = 1 := by
    simp [Align.normal,e,Ne.symm hjk]
  have hnormal_k : Align.normal j (e k) b k = b := by
    simp [Align.normal,e,hjk]
  have hnormal_other (hlj : l ≠ j) (hlk : l ≠ k) :
      Align.normal j (e k) b l = 0 := by
    simp [Align.normal,e,Ne.symm hlj,Ne.symm hlk]
  rw [Align.turn_apply]
  have hden : 1+b^2 ≠ 0 := by positivity
  by_cases hlj : l=j
  · subst l
    rw [show Align.reflect (Align.normal j (e k) b) (Align.reflect (e j) x) j =
        (Align.reflect (e j) x) j -
          (2*vdot (Align.normal j (e k) b) (Align.reflect (e j) x)/
            r2 (Align.normal j (e k) b))*Align.normal j (e k) b j by rfl,
        hdot,turn_ek_normal_sq j k hjk b,hnormal_j,hfirst]
    simp
    field_simp [hden]
    ring
  · by_cases hlk : l=k
    · subst l
      rw [show Align.reflect (Align.normal j (e k) b) (Align.reflect (e j) x) k =
          (Align.reflect (e j) x) k -
            (2*vdot (Align.normal j (e k) b) (Align.reflect (e j) x)/
              r2 (Align.normal j (e k) b))*Align.normal j (e k) b k by rfl,
        hdot,turn_ek_normal_sq j k hjk b,hnormal_k,hfirst]
      simp [Ne.symm hjk]
      field_simp [hden]
      ring
    · rw [show Align.reflect (Align.normal j (e k) b) (Align.reflect (e j) x) l =
          (Align.reflect (e j) x) l -
            (2*vdot (Align.normal j (e k) b) (Align.reflect (e j) x)/
              r2 (Align.normal j (e k) b))*Align.normal j (e k) b l by rfl,
        hdot,turn_ek_normal_sq j k hjk b,hnormal_other hlj hlk,hfirst]
      simp [hlj,hlk]

def coldPlaneSimilarity (j k : Fin d) (hjk : j ≠ k) (b : ℝ) : Similarity d :=
  alignTurnSimilarity j (e k) (ek_j_zero hjk) b

theorem coldPlaneSimilarity_apply (j k : Fin d) (hjk : j ≠ k)
    (b : ℝ) (x : Space d) :
    (coldPlaneSimilarity j k hjk b).act x =
      Align.turn j (e k) (ek_j_zero hjk) b x := by
  simp [coldPlaneSimilarity,alignTurnSimilarity,Align.Orthogonal.sim,
    Similarity.act,Align.turn]

private theorem turnCos_hasDerivAt_zero :
    HasDerivAt (fun b : ℝ => (1-b^2)/(1+b^2)) 0 0 := by
  have hp : HasDerivAt (fun b : ℝ => b^2) 0 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).pow 2) using 1
    norm_num
  have hn : HasDerivAt (fun b : ℝ => 1-b^2) 0 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).sub hp using 1
    norm_num
  have hd : HasDerivAt (fun b : ℝ => 1+b^2) 0 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).add hp using 1
    norm_num
  change HasDerivAt ((fun b : ℝ => 1-b^2)/(fun b : ℝ => 1+b^2)) 0 0
  simpa using hn.div hd (by norm_num)

private theorem turnSin_hasDerivAt_zero :
    HasDerivAt (fun b : ℝ => (2*b)/(1+b^2)) 2 0 := by
  have hn : HasDerivAt (fun b : ℝ => 2*b) 2 0 := by
    simpa [mul_comm] using ((hasDerivAt_id' (0:ℝ)).const_mul (2:ℝ))
  have hp : HasDerivAt (fun b : ℝ => b^2) 0 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).pow 2) using 1
    norm_num
  have hd : HasDerivAt (fun b : ℝ => 1+b^2) 0 0 := by
    convert (hasDerivAt_const (0:ℝ) (1:ℝ)).add hp using 1
    norm_num
  change HasDerivAt ((fun b : ℝ => 2*b)/(fun b : ℝ => 1+b^2)) 2 0
  simpa using hn.div hd (by norm_num)

private theorem turnCos_hasDerivAt (b : ℝ) :
    HasDerivAt (fun z : ℝ => (1-z^2)/(1+z^2))
      (-4*b/(1+b^2)^2) b := by
  have hp : HasDerivAt (fun z : ℝ => z^2) (2*b) b := by
    convert ((hasDerivAt_id' b).pow 2) using 1
    norm_num
  have hn : HasDerivAt (fun z : ℝ => 1-z^2) (-2*b) b := by
    convert (hasDerivAt_const b (1:ℝ)).sub hp using 1
    ring
  have hd : HasDerivAt (fun z : ℝ => 1+z^2) (2*b) b := by
    convert (hasDerivAt_const b (1:ℝ)).add hp using 1
    ring
  have hden : 1+b^2 ≠ 0 := by positivity
  have hh := hn.div hd hden
  change HasDerivAt ((fun z : ℝ => 1-z^2)/(fun z : ℝ => 1+z^2))
    (-4*b/(1+b^2)^2) b
  convert hh using 1
  field_simp [hden]
  ring

private theorem turnSin_hasDerivAt (b : ℝ) :
    HasDerivAt (fun z : ℝ => (2*z)/(1+z^2))
      (2*(1-b^2)/(1+b^2)^2) b := by
  have hn : HasDerivAt (fun z : ℝ => 2*z) 2 b := by
    simpa [mul_comm] using ((hasDerivAt_id' b).const_mul (2:ℝ))
  have hp : HasDerivAt (fun z : ℝ => z^2) (2*b) b := by
    convert ((hasDerivAt_id' b).pow 2) using 1
    norm_num
  have hd : HasDerivAt (fun z : ℝ => 1+z^2) (2*b) b := by
    convert (hasDerivAt_const b (1:ℝ)).add hp using 1
    ring
  have hden : 1+b^2 ≠ 0 := by positivity
  have hh := hn.div hd hden
  change HasDerivAt ((fun z : ℝ => 2*z)/(fun z : ℝ => 1+z^2))
    (2*(1-b^2)/(1+b^2)^2) b
  convert hh using 1
  field_simp [hden]
  ring

def coldPlaneVelocity (j k : Fin d) (b : ℝ) (x : Space d) : Space d :=
  ((-4*b/(1+b^2)^2)*x j - (2*(1-b^2)/(1+b^2)^2)*x k) • e j +
  ((2*(1-b^2)/(1+b^2)^2)*x j + (-4*b/(1+b^2)^2)*x k) • e k

theorem coldPlaneSimilarity_hasDerivAt (j k : Fin d) (hjk : j ≠ k)
    (b : ℝ) (x : Space d) :
    HasDerivAt (fun z : ℝ => (coldPlaneSimilarity j k hjk z).act x)
      (coldPlaneVelocity j k b x) b := by
  apply (hasDerivAt_pi).2
  intro l
  by_cases hlj : l=j
  · subst l
    have heq : (fun z : ℝ => (coldPlaneSimilarity j k hjk z).act x j) =
        fun z => ((1-z^2)/(1+z^2))*x j-(2*z/(1+z^2))*x k := by
      funext z
      rw [coldPlaneSimilarity_apply]
      simpa [hjk] using turn_ek_coord j k hjk z x j
    rw [heq]
    have hh := (turnCos_hasDerivAt b).mul_const (x j) |>.sub
      ((turnSin_hasDerivAt b).mul_const (x k))
    convert hh using 1
    simp [coldPlaneVelocity,e,Ne.symm hjk]
  · by_cases hlk : l=k
    · subst l
      have heq : (fun z : ℝ => (coldPlaneSimilarity j k hjk z).act x k) =
          fun z => (2*z/(1+z^2))*x j+((1-z^2)/(1+z^2))*x k := by
        funext z
        rw [coldPlaneSimilarity_apply]
        simpa [Ne.symm hjk] using turn_ek_coord j k hjk z x k
      rw [heq]
      have hh := (turnSin_hasDerivAt b).mul_const (x j) |>.add
        ((turnCos_hasDerivAt b).mul_const (x k))
      convert hh using 1
      simp [coldPlaneVelocity,e,hjk]
    · have heq : (fun z : ℝ => (coldPlaneSimilarity j k hjk z).act x l) =
          fun _ => x l := by
        funext z
        rw [coldPlaneSimilarity_apply]
        simpa [hlj,hlk] using turn_ek_coord j k hjk z x l
      rw [heq]
      have hh : HasDerivAt (fun _ : ℝ => x l) 0 b := hasDerivAt_const b _
      convert hh using 1
      simp [coldPlaneVelocity,e,Ne.symm hlj,Ne.symm hlk]

private theorem turnCosSlope_abs_le (b : ℝ) :
    |(-4*b/(1+b^2)^2)| ≤ 2 := by
  have hden : 0 < 1+b^2 := by positivity
  have hden1 : 1 ≤ 1+b^2 := by nlinarith [sq_nonneg b]
  have hb : 2*|b| ≤ 1+b^2 := by
    by_cases h : 0 ≤ b
    · rw [abs_of_nonneg h]
      nlinarith [sq_nonneg (b-1)]
    · rw [abs_of_neg (lt_of_not_ge h)]
      nlinarith [sq_nonneg (b+1)]
  have hnum : 4*|b| ≤ 2*(1+b^2) := by nlinarith
  calc
    |(-4*b/(1+b^2)^2)| = (4*|b|)/(1+b^2)^2 := by
      rw [abs_div,abs_mul,abs_neg,abs_of_pos (sq_pos_of_pos hden)]
      ring
    _ ≤ (2*(1+b^2))/(1+b^2)^2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 2/(1+b^2) := by field_simp [ne_of_gt hden]
    _ ≤ 2 := (div_le_iff₀ hden).2 (by nlinarith [hden1])

private theorem turnSinSlope_abs_le (b : ℝ) :
    |(2*(1-b^2)/(1+b^2)^2)| ≤ 2 := by
  have hden : 0 < 1+b^2 := by positivity
  have hden1 : 1 ≤ 1+b^2 := by nlinarith [sq_nonneg b]
  have habs : |1-b^2| ≤ 1+b^2 := abs_le.mpr ⟨by nlinarith [sq_nonneg b],
    by nlinarith [sq_nonneg b]⟩
  have hnum : 2*|1-b^2| ≤ 2*(1+b^2) := by nlinarith
  calc
    |(2*(1-b^2)/(1+b^2)^2)| = (2*|1-b^2|)/(1+b^2)^2 := by
      rw [abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hden)]
      ring
    _ ≤ (2*(1+b^2))/(1+b^2)^2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 2/(1+b^2) := by field_simp [ne_of_gt hden]
    _ ≤ 2 := (div_le_iff₀ hden).2 (by nlinarith [hden1])

private theorem coldPlaneVelocity_coord_bound (j k : Fin d) (hjk : j ≠ k)
    (b : ℝ) (x : Space d) (l : Fin d) (hl : l=j ∨ l=k) :
    |coldPlaneVelocity j k b x l| ≤ 2*(|x j|+|x k|) := by
  rcases hl with hlj | hlk
  · subst l
    have heq : coldPlaneVelocity j k b x j =
        (-4*b/(1+b^2)^2)*x j - (2*(1-b^2)/(1+b^2)^2)*x k := by
      simp [coldPlaneVelocity,e,Ne.symm hjk]
    rw [heq]
    calc
      abs (((-4*b/(1+b^2)^2)*x j) - ((2*(1-b^2)/(1+b^2)^2)*x k)) ≤
          abs ((-4*b/(1+b^2)^2)*x j) + abs ((2*(1-b^2)/(1+b^2)^2)*x k) := by
            rw [show ((-4*b/(1+b^2)^2)*x j) - ((2*(1-b^2)/(1+b^2)^2)*x k) =
              ((-4*b/(1+b^2)^2)*x j) + -((2*(1-b^2)/(1+b^2)^2)*x k) by ring]
            calc
              abs (((-4*b/(1+b^2)^2)*x j) + -((2*(1-b^2)/(1+b^2)^2)*x k)) ≤
                  abs ((-4*b/(1+b^2)^2)*x j) +
                    abs (-((2*(1-b^2)/(1+b^2)^2)*x k)) := abs_add_le _ _
              _ = abs ((-4*b/(1+b^2)^2)*x j) +
                    abs ((2*(1-b^2)/(1+b^2)^2)*x k) := by rw [abs_neg]
      _ = abs (-4*b/(1+b^2)^2)*abs (x j) +
          abs (2*(1-b^2)/(1+b^2)^2)*abs (x k) := by
            simp only [abs_mul]
      _ ≤ 2*(abs (x j)+abs (x k)) := by
            nlinarith [turnCosSlope_abs_le b,turnSinSlope_abs_le b,
              abs_nonneg (x j),abs_nonneg (x k)]
  · subst l
    have heq : coldPlaneVelocity j k b x k =
        (2*(1-b^2)/(1+b^2)^2)*x j + (-4*b/(1+b^2)^2)*x k := by
      simp [coldPlaneVelocity,e,hjk]
    rw [heq]
    calc
      abs (((2*(1-b^2)/(1+b^2)^2)*x j) + ((-4*b/(1+b^2)^2)*x k)) ≤
          abs ((2*(1-b^2)/(1+b^2)^2)*x j) + abs ((-4*b/(1+b^2)^2)*x k) :=
            abs_add_le ((2*(1-b^2)/(1+b^2)^2)*x j) ((-4*b/(1+b^2)^2)*x k)
      _ = abs (2*(1-b^2)/(1+b^2)^2)*abs (x j) +
          abs (-4*b/(1+b^2)^2)*abs (x k) := by simp only [abs_mul]
      _ ≤ 2*(abs (x j)+abs (x k)) := by
            nlinarith [turnCosSlope_abs_le b,turnSinSlope_abs_le b,
              abs_nonneg (x j),abs_nonneg (x k)]

private theorem fderiv_coldPlaneVelocity (φ : Space d → ℝ)
    (j k : Fin d) (hjk : j ≠ k) (b : ℝ) (x y : Space d) :
    fderiv ℝ φ y (coldPlaneVelocity j k b x) =
      D j φ y * coldPlaneVelocity j k b x j +
        D k φ y * coldPlaneVelocity j k b x k := by
  unfold coldPlaneVelocity D
  simp only [map_add, map_smul, smul_eq_mul]
  simp [e,hjk,Ne.symm hjk]
  ring

private theorem coldPlaneVelocity_zero (j k : Fin d) (hjk : j ≠ k) (x : Space d) :
    coldPlaneVelocity j k 0 x = 2*x j • e k - 2*x k • e j := by
  ext l
  by_cases hlj : l=j
  · subst l
    simp [coldPlaneVelocity,e,Ne.symm hjk]
    ring
  · by_cases hlk : l=k
    · subst l
      simp [coldPlaneVelocity,e,hjk]
      ring
    · simp [coldPlaneVelocity,e,Ne.symm hlj,Ne.symm hlk]

private theorem coldPlaneSimilarity_zero (j k : Fin d) (hjk : j ≠ k) (x : Space d) :
    (coldPlaneSimilarity j k hjk 0).act x = x := by
  ext l
  rw [coldPlaneSimilarity_apply,turn_ek_coord j k hjk 0 x l]
  by_cases hlj : l=j
  · simp [hlj]
  · by_cases hlk : l=k <;> simp [hlj,hlk,Ne.symm hjk]

theorem coldPlaneSimilarity_hasDerivAt_zero (j k : Fin d) (hjk : j ≠ k)
    (x : Space d) :
    HasDerivAt (fun b : ℝ => (coldPlaneSimilarity j k hjk b).act x)
      (2*x j • e k - 2*x k • e j) 0 := by
  apply (hasDerivAt_pi).2
  intro l
  by_cases hlj : l=j
  · subst l
    have heq : (fun b : ℝ => (coldPlaneSimilarity j k hjk b).act x j) =
        fun b => ((1-b^2)/(1+b^2))*x j-(2*b/(1+b^2))*x k := by
      funext b
      rw [coldPlaneSimilarity_apply]
      simpa [hjk] using turn_ek_coord j k hjk b x j
    rw [heq]
    have hh := (turnCos_hasDerivAt_zero.mul_const (x j)).sub
      (turnSin_hasDerivAt_zero.mul_const (x k))
    convert hh using 1
    simp [e,Ne.symm hjk]
    ring
  · by_cases hlk : l=k
    · subst l
      have heq : (fun b : ℝ => (coldPlaneSimilarity j k hjk b).act x k) =
          fun b => (2*b/(1+b^2))*x j+((1-b^2)/(1+b^2))*x k := by
        funext b
        rw [coldPlaneSimilarity_apply]
        simpa [Ne.symm hjk] using turn_ek_coord j k hjk b x k
      rw [heq]
      have hh := (turnSin_hasDerivAt_zero.mul_const (x j)).add
        (turnCos_hasDerivAt_zero.mul_const (x k))
      convert hh using 1
      simp [e,hjk]
      ring
    · have heq : (fun b : ℝ => (coldPlaneSimilarity j k hjk b).act x l) =
          fun _ => x l := by
        funext b
        rw [coldPlaneSimilarity_apply]
        simpa [hlj,hlk] using turn_ek_coord j k hjk b x l
      rw [heq]
      have hh : HasDerivAt (fun _ : ℝ => x l) 0 0 := hasDerivAt_const 0 _
      convert hh using 1
      simp [e,Ne.symm hlj,Ne.symm hlk]

theorem invariant_cold_rotation_first
    {M : ℝ → Fin d → ℝ} {ν : Curve d}
    (h : LinearLaw M ν) (axis j k : Fin d)
    (hjk : j ≠ k) (hja : j ≠ axis) (hka : k ≠ axis)
    (mAxis mCold : ℝ → ℝ)
    (hM : ∀ t i, M t i = if i = axis then mAxis t else mCold t)
    (a : ℝ) (h₀ : ν 0 = Measure.dirac (a • e axis))
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0))
    (ha : ∀ t, 0 ≤ t → Allowed (M t))
    (t : ℝ) (ht : 0 ≤ t)
    (φ : Space d → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    pairing (ν t) (rot j k φ) = 0 := by
  let μ := ν t
  let _ := h.prob t ht
  let P : ℝ → Similarity d := fun b => coldPlaneSimilarity j k hjk b
  let U : ℝ → Space d → ℝ := fun b x => φ ((P b).act x)
  let U' : ℝ → Space d → ℝ := fun b x =>
    D j φ ((P b).act x) * coldPlaneVelocity j k b x j +
      D k φ ((P b).act x) * coldPlaneVelocity j k b x k
  obtain ⟨Cφ,hCφ⟩ := hc.exists_bound_of_continuous hφ.continuous
  have hUmeas (b : ℝ) : AEStronglyMeasurable (U b) μ := by
    exact (hφ.continuous.comp (P b).continuous).aestronglyMeasurable
  have hUInt (b : ℝ) : Integrable (U b) μ := by
    refine (integrable_const Cφ).mono' (hUmeas b) ?_
    exact ae_of_all _ fun x => hCφ ((P b).act x)
  obtain ⟨Cj,hCj⟩ :=
    (hc.fderiv_apply ℝ (e j)).exists_bound_of_continuous (smooth_D j hφ).continuous
  obtain ⟨Ck,hCk⟩ :=
    (hc.fderiv_apply ℝ (e k)).exists_bound_of_continuous (smooth_D k hφ).continuous
  let C := Cj+Ck+1
  have hCj0 : 0 ≤ Cj := le_trans (norm_nonneg _) (hCj (0:Space d))
  have hCk0 : 0 ≤ Ck := le_trans (norm_nonneg _) (hCk (0:Space d))
  have hCj' (x : Space d) : |D j φ x| ≤ Cj := by
    simpa only [Real.norm_eq_abs,D] using hCj x
  have hCk' (x : Space d) : |D k φ x| ≤ Ck := by
    simpa only [Real.norm_eq_abs,D] using hCk x
  have hU'cont (b : ℝ) : Continuous (U' b) := by
    have hP : Continuous (P b).act := (P b).continuous
    have hV : Continuous (fun x => coldPlaneVelocity j k b x) := by
      unfold coldPlaneVelocity
      fun_prop
    have hvj : Continuous (fun x => coldPlaneVelocity j k b x j) :=
      (continuous_apply j).comp hV
    have hvk : Continuous (fun x => coldPlaneVelocity j k b x k) :=
      (continuous_apply k).comp hV
    exact ((smooth_D j hφ).continuous.comp hP).mul hvj |>.add
      (((smooth_D k hφ).continuous.comp hP).mul hvk)
  have hU'bound (b : ℝ) (x : Space d) :
      ‖U' b x‖ ≤ 4*C*(|x j|+|x k|) := by
    have hVj := coldPlaneVelocity_coord_bound j k hjk b x j (Or.inl rfl)
    have hVk := coldPlaneVelocity_coord_bound j k hjk b x k (Or.inr rfl)
    have hDjj := hCj' ((P b).act x)
    have hDkk := hCk' ((P b).act x)
    have hS : 0 ≤ |x j|+|x k| := add_nonneg (abs_nonneg _) (abs_nonneg _)
    have hAj : 0 ≤ Cj := hCj0
    have hAk : 0 ≤ Ck := hCk0
    dsimp [U']
    change abs (D j φ ((P b).act x) * coldPlaneVelocity j k b x j +
      D k φ ((P b).act x) * coldPlaneVelocity j k b x k) ≤
      4*C*(abs (x j)+abs (x k))
    calc
      abs (D j φ ((P b).act x) * coldPlaneVelocity j k b x j +
        D k φ ((P b).act x) * coldPlaneVelocity j k b x k) ≤
          abs (D j φ ((P b).act x) * coldPlaneVelocity j k b x j) +
            abs (D k φ ((P b).act x) * coldPlaneVelocity j k b x k) := abs_add_le _ _
      _ = abs (D j φ ((P b).act x))*abs (coldPlaneVelocity j k b x j) +
          abs (D k φ ((P b).act x))*abs (coldPlaneVelocity j k b x k) := by simp only [abs_mul]
      _ ≤ Cj*(2*(abs (x j)+abs (x k))) + Ck*(2*(abs (x j)+abs (x k))) := by
          gcongr
      _ ≤ 4*C*(abs (x j)+abs (x k)) := by
          dsimp [C]
          nlinarith
  have hjRaw : Integrable (fun x : Space d => x j) μ :=
    (h.second t ht).velocity j |>.integrable (by norm_num)
  have hkRaw : Integrable (fun x : Space d => x k) μ :=
    (h.second t ht).velocity k |>.integrable (by norm_num)
  have hjAbs : Integrable (fun x : Space d => |x j|) μ := by
    simpa only [Real.norm_eq_abs] using hjRaw.norm
  have hkAbs : Integrable (fun x : Space d => |x k|) μ := by
    simpa only [Real.norm_eq_abs] using hkRaw.norm
  have hMajorInt : Integrable (fun x : Space d => 4*C*(|x j|+|x k|)) μ :=
    (hjAbs.add hkAbs).const_mul (4*C)
  have hPointwise (x : Space d) (b : ℝ) : HasDerivAt (fun z => U z x) (U' b x) b := by
    have hcomp := (hφ.differentiable (by simp) ((P b).act x)).hasFDerivAt.comp_hasDerivAt b
      (coldPlaneSimilarity_hasDerivAt j k hjk b x)
    have hcoord := fderiv_coldPlaneVelocity φ j k hjk b x ((P b).act x)
    simpa [U,U',Function.comp_def,hcoord] using hcomp
  have hIntDeriv := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := U) (F' := U') (s := Metric.ball (0:ℝ) 1) (x₀ := 0)
    (Metric.ball_mem_nhds _ zero_lt_one)
    (Filter.Eventually.of_forall fun b => hUmeas b) (hUInt 0)
    (hU'cont 0).aestronglyMeasurable
    (ae_of_all _ fun x b hb => hU'bound b x)
    hMajorInt (ae_of_all _ fun x b hb => hPointwise x b)
  have hInvariantIntegral (b : ℝ) :
      pairing μ φ = ∫ x, U b x ∂μ := by
    have hwj : (e k) j = 0 := by simp [e,Ne.symm hjk]
    have hwaxis : (e k) axis = 0 := by simp [e,hka]
    have hLaw := CommonLinear.alignTurn_law_invariant h axis j (e k) hwj hwaxis hja b
      mAxis mCold hM a h₀ hm ha t ht
    have heq := congrArg (fun ρ : Measure (Space d) => pairing ρ φ) hLaw
    have hp := (coldPlaneSimilarity j k hjk b).image_pairing zero_lt_one μ φ
    rw [coldPlaneSimilarity] at hp
    rw [hp] at heq
    simpa [U,P,μ,pairing,Function.comp_def,coldPlaneSimilarity] using heq
  have hconst : (fun b : ℝ => ∫ x, U b x ∂μ) = fun _ => pairing μ φ := by
    funext b
    exact (hInvariantIntegral b).symm
  rw [hconst] at hIntDeriv
  have hzero := hIntDeriv.2.unique (hasDerivAt_const (0:ℝ) (pairing μ φ))
  have hAtZero : (fun x => U' 0 x) = fun x => 2*rot j k φ x := by
    funext x
    dsimp [U']
    rw [coldPlaneSimilarity_zero j k hjk x,coldPlaneVelocity_zero j k hjk x]
    simp [rot,D,e,hjk,Ne.symm hjk]
    ring
  rw [hAtZero,integral_const_mul] at hzero
  have hrotZero : 2*pairing μ (rot j k φ) = 0 := by simpa [pairing] using hzero
  nlinarith

private theorem compact_rot_test (j k : Fin d) {φ : Space d → ℝ}
    (hc : HasCompactSupport φ) : HasCompactSupport (rot j k φ) := by
  have hDk : HasCompactSupport (D k φ) := hc.fderiv_apply ℝ (e k)
  have hDj : HasCompactSupport (D j φ) := hc.fderiv_apply ℝ (e j)
  have h₁ : HasCompactSupport (fun x : Space d => x j * D k φ x) :=
    hDk.mul_left (f := fun x : Space d => x j)
  have h₂ : HasCompactSupport (fun x : Space d => x k * D j φ x) :=
    hDj.mul_left (f := fun x : Space d => x k)
  have hsub : HasCompactSupport
      (fun x : Space d => x j * D k φ x - x k * D j φ x) := h₁.add h₂.neg
  change HasCompactSupport (fun x : Space d => x j * D k φ x - x k * D j φ x)
  exact hsub

theorem invariant_cold_rotation_second
    {M : ℝ → Fin d → ℝ} {ν : Curve d}
    (h : LinearLaw M ν) (axis j k : Fin d)
    (hjk : j ≠ k) (hja : j ≠ axis) (hka : k ≠ axis)
    (mAxis mCold : ℝ → ℝ)
    (hM : ∀ t i, M t i = if i = axis then mAxis t else mCold t)
    (a : ℝ) (h₀ : ν 0 = Measure.dirac (a • e axis))
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0))
    (ha : ∀ t, 0 ≤ t → Allowed (M t))
    (t : ℝ) (ht : 0 ≤ t)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    pairing (ν t) (rot j k (rot j k φ)) = 0 := by
  exact invariant_cold_rotation_first h axis j k hjk hja hka mAxis mCold hM a h₀ hm ha t ht
    (rot j k φ) (smooth_rot j k hφ) (compact_rot_test j k hc)

def coldAngularPart (axis : Fin d) (φ : Space d → ℝ) (x : Space d) : ℝ :=
  half (fun i j => if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x)

private theorem integrable_compact_probability {μ : Measure (Space d)}
    [IsProbabilityMeasure μ] {f : Space d → ℝ}
    (hf : Continuous f) (hc : HasCompactSupport f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hf
  exact (integrable_const C).mono' hf.aestronglyMeasurable (ae_of_all _ hC)

private theorem compact_coldAngularPart (axis : Fin d) {φ : Space d → ℝ}
    (hc : HasCompactSupport φ) :
    HasCompactSupport (coldAngularPart axis φ) := by
  have hterm (i j : Fin d) : HasCompactSupport
      (fun x : Space d => if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x) := by
    by_cases h : i=axis ∨ j=axis
    · simp [h,HasCompactSupport,tsupport,Function.support]
    · simpa [h] using compact_rot_test i j (compact_rot_test i j hc)
  have hinner (i : Fin d) : HasCompactSupport
      (fun x : Space d => ∑ j, if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x) :=
    compact_sum Finset.univ (fun j x => if i=axis ∨ j=axis then 0 else
      rot i j (rot i j φ) x) (hterm i)
  have hsum : HasCompactSupport
      (fun x : Space d => ∑ i, ∑ j, if i=axis ∨ j=axis then 0 else
        rot i j (rot i j φ) x) :=
    compact_sum Finset.univ (fun i x => ∑ j, if i=axis ∨ j=axis then 0 else
      rot i j (rot i j φ) x) hinner
  change HasCompactSupport (fun x : Space d =>
    (∑ i, ∑ j, if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x)/2)
  have hmul : HasCompactSupport
      ((fun x : Space d => ∑ i, ∑ j,
          if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x) *
        (fun _ : Space d => (2:ℝ)⁻¹)) :=
    hsum.mul_right (f' := fun _ : Space d => (2:ℝ)⁻¹)
  have heq : (fun x : Space d =>
      (∑ i, ∑ j, if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x)/2) =
      (fun x : Space d => ∑ i, ∑ j,
        if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x) *
        (fun _ : Space d => (2:ℝ)⁻¹) := by
    funext x
    simp [div_eq_mul_inv]
  exact heq ▸ hmul

theorem coldAngularPart_pairing_zero
    {M : ℝ → Fin d → ℝ} {ν : Curve d}
    (h : LinearLaw M ν) (axis : Fin d)
    (mAxis mCold : ℝ → ℝ)
    (hM : ∀ t i, M t i = if i=axis then mAxis t else mCold t)
    (a : ℝ) (h₀ : ν 0 = Measure.dirac (a • e axis))
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0))
    (ha : ∀ t, 0 ≤ t → Allowed (M t))
    (t : ℝ) (ht : 0 ≤ t)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    pairing (ν t) (coldAngularPart axis φ) = 0 := by
  let μ := ν t
  let _ := h.prob t ht
  have hEntry (i j : Fin d) : Mean μ 0
      (fun x => if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x) := by
    by_cases hAxis : i=axis ∨ j=axis
    · refine ⟨?_, ?_⟩
      · simp [hAxis]
      · simp [hAxis]
    · have hia : i ≠ axis := fun he => hAxis (Or.inl he)
      have hja : j ≠ axis := fun he => hAxis (Or.inr he)
      by_cases hij : i=j
      · subst j
        have hZero : (fun x : Space d => if i=axis ∨ i=axis then 0 else
            rot i i (rot i i φ) x) = 0 := by
          funext x
          simp [hia,rot]
        refine ⟨?_, ?_⟩
        · rw [hZero]
          exact integrable_zero _ _ _
        · rw [hZero]
          simp
      · have hRot := invariant_cold_rotation_second h axis i j hij hia hja
          mAxis mCold hM a h₀ hm ha t ht φ hφ hc
        have hCont := (smooth_rot i j (smooth_rot i j hφ)).continuous
        have hComp := compact_rot_test i j (compact_rot_test i j hc)
        have hCont' : Continuous (fun x : Space d => if i=axis ∨ j=axis then 0 else
            rot i j (rot i j φ) x) := by simpa [hAxis] using hCont
        have hComp' : HasCompactSupport (fun x : Space d => if i=axis ∨ j=axis then 0 else
            rot i j (rot i j φ) x) := by simpa [hAxis] using hComp
        refine ⟨integrable_compact_probability hCont' hComp', ?_⟩
        simpa [hAxis,μ,pairing] using hRot
  have hAll0 : Mean μ 0 (fun x => ∑ i, ∑ j,
      if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x) := by
    simpa using (Mean.univ fun i => Mean.univ fun j => hEntry i j)
  have hHalf := hAll0.div 2
  have hValue := hHalf.value
  simpa [coldAngularPart,half,pairing,μ] using hValue

def axisReducedBackward (axis : Fin d) (M : Fin d → ℝ) (φ : Space d → ℝ) :
    Space d → ℝ := fun x => Landau.Velocity.backward M φ x -
      (1/order d)*coldAngularPart axis φ x

private theorem continuous_coldAngularPart (axis : Fin d) {φ : Space d → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : Continuous (coldAngularPart axis φ) := by
  have hterm (i j : Fin d) : Continuous (fun x : Space d =>
      if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x) := by
    by_cases h : i=axis ∨ j=axis
    · simpa [h] using (continuous_const : Continuous (fun _ : Space d => (0:ℝ)))
    · simpa [h] using (smooth_rot i j (smooth_rot i j hφ)).continuous
  have hinner (i : Fin d) : Continuous (fun x : Space d =>
      ∑ j, if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x) :=
    continuous_finsetSum Finset.univ (fun j _ => hterm i j)
  have hsum : Continuous (fun x : Space d => ∑ i, ∑ j,
      if i=axis ∨ j=axis then 0 else rot i j (rot i j φ) x) :=
    continuous_finsetSum Finset.univ (fun i _ => hinner i)
  unfold coldAngularPart half
  exact hsum.div_const 2

theorem pairing_axisReducedBackward_eq
    {M : ℝ → Fin d → ℝ} {ν : Curve d}
    (h : LinearLaw M ν) (axis : Fin d)
    (mAxis mCold : ℝ → ℝ)
    (hM : ∀ t i, M t i = if i=axis then mAxis t else mCold t)
    (a : ℝ) (h₀ : ν 0 = Measure.dirac (a • e axis))
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0))
    (ha : ∀ t, 0 ≤ t → Allowed (M t))
    (t : ℝ) (ht : 0 ≤ t)
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    pairing (ν t) (Landau.Velocity.backward (M t) φ) =
      pairing (ν t) (axisReducedBackward axis (M t) φ) := by
  let μ := ν t
  let _ := h.prob t ht
  have hBackInt : Integrable (Landau.Velocity.backward (M t) φ) μ :=
    integrable_compact_probability (smooth_backward (M t) hφ).continuous
      (compact_backward (M t) hc)
  have hColdCont : Continuous (coldAngularPart axis φ) :=
    continuous_coldAngularPart axis hφ
  have hColdComp : HasCompactSupport (coldAngularPart axis φ) := compact_coldAngularPart axis hc
  have hColdInt : Integrable (coldAngularPart axis φ) μ :=
    integrable_compact_probability hColdCont hColdComp
  have hScaled : Integrable (fun x : Space d => (1/order d)*coldAngularPart axis φ x) μ :=
    (hColdInt.const_mul (1/order d)).congr (ae_of_all _ fun x => by ring)
  have hZero : (∫ x, coldAngularPart axis φ x ∂μ) = 0 := by
    simpa [pairing,μ] using coldAngularPart_pairing_zero h axis mAxis mCold hM a h₀ hm ha t ht
      φ hφ hc
  change (∫ x, Landau.Velocity.backward (M t) φ x ∂μ) =
    ∫ x, (Landau.Velocity.backward (M t) φ x -
      (1/order d)*coldAngularPart axis φ x) ∂μ
  rw [integral_sub hBackInt hScaled,integral_const_mul,hZero]
  ring

theorem LinearLaw.axisReduced_equation
    {M : ℝ → Fin d → ℝ} {ν : Curve d}
    (h : LinearLaw M ν) (axis : Fin d)
    (mAxis mCold : ℝ → ℝ)
    (hM : ∀ t i, M t i = if i=axis then mAxis t else mCold t)
    (a : ℝ) (h₀ : ν 0 = Measure.dirac (a • e axis))
    (hm : ∀ i, ContinuousOn (fun t => M t i) (Ici 0))
    (ha : ∀ t, 0 ≤ t → Allowed (M t))
    (φ : Space d → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    TimeEquation (fun t => pairing (ν t) φ)
      (fun t => pairing (ν t) (axisReducedBackward axis (M t) φ)) := by
  intro η hη
  have hOld := h.equation φ hφ hc η hη
  apply hOld.congr
  intro t
  by_cases ht : 0 ≤ t
  · simp only [weakIntegrand]
    rw [pairing_axisReducedBackward_eq h axis mAxis mCold hM a h₀ hm ha t ht φ hφ hc]
  · have hnot : t ∉ Ici (0:ℝ) := by simpa using (not_le.mpr (lt_of_not_ge ht))
    rw [hη.zero_outside (F := fun t => pairing (ν t) φ)
      (G := fun t => pairing (ν t) (Landau.Velocity.backward (M t) φ)) hnot]
    rw [hη.zero_outside (F := fun t => pairing (ν t) φ)
      (G := fun t => pairing (ν t) (axisReducedBackward axis (M t) φ)) hnot]

end
end Landau.Sharp
