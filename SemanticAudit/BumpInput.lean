module

public import SemanticAudit.Identification
public import SemanticAudit.Infinite

@[expose] public section

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

open Landau Landau.Velocity

variable {d : ℕ}

/-- A smooth, compactly supported bump squared has finite and strictly positive
closed Fisher dissipation, while remaining far from a Maxwellian. -/
theorem bump_input (hd : 2 ≤ d) :
    ∃ h : V d → ℝ, Admissible h ∧ Continuous h ∧ HasCompactSupport h ∧
      (∀ x, 0 ≤ h x) ∧ 0 < mass h ∧ 0 < Dcl h ∧ Dcl h ≠ ⊤ := by
  let h : V d → ℝ := fun x => Velocity.cut (d := d) 0 x * Velocity.cut (d := d) 0 x
  have hsm : ContDiff ℝ ∞ h :=
    (Velocity.smooth_cut (d := d) 0).mul (Velocity.smooth_cut (d := d) 0)
  have hc : Continuous h := hsm.continuous
  have hcp : HasCompactSupport h := by
    exact (Velocity.cut_compact (d := d) 0).mul_left
  have hnonneg (x : V d) : 0 ≤ h x := mul_self_nonneg _
  have hInt : Integrable h := hc.integrable_of_hasCompactSupport hcp
  have hEnergy : Integrable (fun x => lengthSq x * h x) := by
    have hEcp : HasCompactSupport (fun x => lengthSq x * h x) := hcp.mul_left
    have hlen : lengthSq (d := d) = Velocity.r2 (d := d) := by
      funext x
      simp [lengthSq, Velocity.r2, pow_two]
    have hEcont : Continuous (fun x => lengthSq x * h x) := by
      rw [hlen]
      exact (Velocity.smooth_r2 (d := d)).continuous.mul hc
    exact hEcont.integrable_of_hasCompactSupport hEcp
  have ha : Admissible h := ⟨ae_of_all _ hnonneg, hInt, hEnergy⟩
  have hzero : Velocity.cut (d := d) 0 0 = 1 := by
    unfold Velocity.cut
    have hz : Velocity.scale 0 * Velocity.r2 (0 : V d) = 0 := by
      simp [Velocity.scale, Velocity.r2]
    rw [hz]
    exact Velocity.bump.one_of_mem_closedBall (Metric.mem_closedBall_self
      Velocity.bump.rIn_pos.le)
  have hmass : 0 < mass h := by
    unfold mass
    apply hc.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcp hnonneg
    change Velocity.cut (d := d) 0 0 * Velocity.cut (d := d) 0 0 ≠ 0
    rw [hzero]
    norm_num
  have hρ : Velocity.Density h := ⟨hInt, hnonneg⟩
  have hsqrt : Velocity.sqrtDensity h = Velocity.cut (d := d) 0 := by
    funext x
    rw [Velocity.sqrtDensity]
    change Real.sqrt (Velocity.cut (d := d) 0 x * Velocity.cut (d := d) 0 x) = _
    have he : Velocity.cut (d := d) 0 x * Velocity.cut (d := d) 0 x =
        (Velocity.cut (d := d) 0 x)^2 := by ring
    rw [he, Real.sqrt_sq_eq_abs]
    exact abs_of_nonneg (Velocity.bump.nonneg' _)
  let G : Velocity.VectorField d := Velocity.gradientOf (Velocity.cut (d := d) 0)
  have hgrad : Velocity.WeakGradient (Velocity.sqrtDensity h) G := by
    rw [hsqrt]
    exact Velocity.smooth_weak_gradient (Velocity.smooth_cut (d := d) 0)
  have hG (c : Velocity.Channel d) :
      MemLp (Velocity.fieldComponent G c) 2 volume := by
    rcases c with i | ij
    · exact (Velocity.smooth_D i (Velocity.smooth_cut (d := d) 0)).continuous
        |>.memLp_of_hasCompactSupport (p := 2)
          ((Velocity.cut_compact (d := d) 0).fderiv_apply ℝ (Velocity.e i))
    · rcases ij with ⟨i,j⟩
      have hz : Velocity.fieldComponent G (.inr (i,j)) = 0 := by
        funext x
        change Velocity.skewField x (G x) i j = 0
        change Velocity.rot i j (Velocity.cut (d := d) 0) x = 0
        exact Velocity.rot_cut i j 0 x
      rw [hz]
      simp
  have hfinite : IsFiniteMeasure (Velocity.densityMeasure h) := hρ.finite
  have hcost : Velocity.gradientCost (Velocity.densityMeasure h) G ≠ ⊤ :=
    @Landau.Velocity.ArticleFlow.finite_cost d (Velocity.densityMeasure h) hfinite hd
      (admissible_second ha) G hG
  have hF : Velocity.closedF h ≠ ⊤ := by
    rw [hgrad.closedF_eq]
    exact ENNReal.mul_ne_top (by norm_num) hcost
  have hDfinite : Dcl h ≠ ⊤ :=
    ne_top_of_le_ne_top hF (by rw [Dcl_eq_closed ha]; exact tsub_le_self)
  have hmρ : 0 < Velocity.mass (Velocity.densityMeasure h) := by
    rw [hρ.mass_eq]
    exact hmass
  have hDpos : 0 < Dcl h := by
    by_contra hnot
    have hz : Dcl h = 0 := le_antisymm (le_of_not_gt hnot) bot_le
    have hz' : Velocity.closedD h = 0 := by rw [← Dcl_eq_closed ha]; exact hz
    have hMax : Velocity.Maxwellian h :=
      (hρ.zero_iff hd (admissible_second ha) hmρ).mp hz'
    rcases hMax with ⟨m,T,c,hm,hT,he⟩
    let i0 : Fin d := ⟨0, by omega⟩
    let x : V d := fun i => if i = i0 then 2 else 0
    have hr2 : Velocity.r2 x = 4 := by
      classical
      simp only [Velocity.r2]
      rw [Finset.sum_eq_single i0]
      · norm_num [x]
      · intro i hi hne
        simp [x, hne]
      · intro hi
        exact (hi (Finset.mem_univ i0)).elim
    have hcutx : Velocity.cut (d := d) 0 x = 0 := by
      unfold Velocity.cut
      have hx : Velocity.bump.rOut ≤
          dist (Velocity.scale 0 * Velocity.r2 x) (0 : ℝ) := by
        rw [Velocity.scale, hr2]
        norm_num [Velocity.bump, Real.dist_eq]
      apply Velocity.bump.zero_of_le_dist
      exact hx
    have hhx : h x = 0 := by simp [h, hcutx]
    have hEq := (Continuous.ae_eq_iff_eq volume hc
      (continuous_const.mul ((Velocity.smooth_gauss T).continuous.comp
        (continuous_id.sub continuous_const)))).mp he
    have hpos : 0 < m * Velocity.gauss T (x-c) :=
      mul_pos hm (Velocity.gauss_pos _ hT)
    have hxEq : h x = m * Velocity.gauss T (x-c) := congrFun hEq x
    rw [hhx] at hxEq
    exact (ne_of_gt hpos) hxEq.symm
  exact ⟨h, ha, hc, hcp, hnonneg, hmass, hDpos, hDfinite⟩

end
end Article
