module

public import Landau.TwoBeams
public import Landau.TaggedScaling

@[expose] public section

/-! First moments and longitudinal and transverse variances of one conditional
branch of the two-beam solution after normalized Gaussian regularization. -/

namespace Landau.Velocity.Twin
open MeasureTheory Set Filter Topology Walk Atom Atom.Beams LinearMoments
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {d : ℕ} {μ : Measure (Space d)} {ν : Curve d} {t h : ℝ}

private theorem coord_solution (hs : Standard μ) (hl : LinearLaw (prescribed μ) ν)
    (j : Fin d) (ht : 0 ≤ t) :
    firstMoment (ν t) j = Real.exp (-2*t) * firstMoment (ν 0) j := by
  have hM : ∀ k u, 0 ≤ u → |prescribed μ u k| ≤ 2 :=
    fun k _ hu => prescribed_abs_le_two (ν := fun _ => μ) hs hl.dim k hu
  have hc : ContinuousOn (fun s => firstMoment (ν s) j) (Ici (0:ℝ)) :=
    moment_continuous (Conservation.coordinateMoment_spec j) hl hl.dim hM
  have hode : ∀ s, 0 < s → HasDerivAt (fun u => firstMoment (ν u) j)
      (2 * (0 - firstMoment (ν s) j)) s := by
    intro s hs'
    have hd := moment_deriv (Conservation.coordinateMoment_spec j) hl hl.dim hM
      (rhs_coordinate_continuous hl hl.dim hM j) hs'
    rw [rhs_coordinate hl hl.dim j hs'.le] at hd
    simpa [Conservation.coordinateMoment, firstMoment, pairing] using hd
  simpa using HighMoments.scalar_linear_ode_solution hc hode ht

private theorem branch_trace (hs : Standard μ) (hl : LinearLaw (prescribed μ) ν)
    (he : ∫ x, r2 x ∂ν 0 = (d:ℝ)) (ht : 0 ≤ t) :
    (∑ k, diagonal (ν t) k) = (d:ℝ) := by
  let E : ℝ → ℝ := fun s => ∫ x, r2 x ∂ν s
  have hM : ∀ k u, 0 ≤ u → |prescribed μ u k| ≤ 2 :=
    fun k _ hu => prescribed_abs_le_two (ν := fun _ => μ) hs hl.dim k hu
  have hc : ContinuousOn E (Ici (0:ℝ)) :=
    moment_continuous HighMoments.r2_polynomialMoment hl hl.dim hM
  have hode : ∀ s, 0 < s → HasDerivAt E (2*((d:ℝ)-E s)) s := by
    intro s hs'
    have hd := moment_deriv HighMoments.r2_polynomialMoment hl hl.dim hM
      (rhs_r2_continuous hl hl.dim hM (prescribed_cont μ)) hs'
    have htrace := (hs.prescribed_allowed hl.dim hs'.le).trace
    have hdiag : E s = ∑ k, diagonal (ν s) k := (hl.second s hs'.le).total.value
    rw [rhs_r2 hl hl.dim hs'.le,htrace,← hdiag] at hd
    apply HasDerivAt.congr_deriv hd
    dsimp [E]
    ring
  have hsol := HighMoments.scalar_linear_ode_solution hc hode ht
  have hinit : E 0 = (d:ℝ) := he
  rw [hinit] at hsol
  rw [← (hl.second t ht).total.value]
  simpa [E] using hsol

private theorem branch_diagonal (hs : Standard μ) (hl : LinearLaw (prescribed μ) ν)
    (he : ∫ x, r2 x ∂ν 0 = (d:ℝ)) (j : Fin d)
    (h0 : diagonal (ν 0) j = diagonal μ j) (ht : 0 ≤ t) :
    diagonal (ν t) j = 1 + thermalFactor d t * (diagonal μ j - 1) := by
  let M := prescribed μ
  let P : ℝ → ℝ := fun s => rawMoment (ν s) j j - ((d:ℝ)-order d*M s j)
  have hM : ∀ k u, 0 ≤ u → |M u k| ≤ 2 :=
    fun k _ hu => prescribed_abs_le_two (ν := fun _ => μ) hs hl.dim k hu
  have hc : ContinuousOn P (Ici (0:ℝ)) :=
    (moment_continuous (Conservation.pairMoment_spec j j) hl hl.dim hM).sub
      (continuousOn_const.sub (continuousOn_const.mul (prescribed_cont μ j).continuousOn))
  have hq : order d ≠ 0 := (order_pos hl.dim).ne'
  have hode : ∀ s, 0 < s → HasDerivAt P ((4+2/order d)*(0-P s)) s := by
    intro s hs'
    have hraw := moment_deriv (Conservation.pairMoment_spec j j) hl hl.dim hM
      (rhs_pairMoment_continuous hl hl.dim hM (prescribed_cont μ) j j) hs'
    have htarget := ((prescribed_derivative μ j s).const_mul (order d)).const_sub (d:ℝ)
    apply HasDerivAt.congr_deriv (hraw.sub htarget)
    rw [rhs_pairMoment hl hl.dim hs'.le, ite_eq_left rfl, ite_eq_left rfl, branch_trace hs hl he hs'.le]
    dsimp [P,M,driftRate]
    unfold order at hq ⊢
    field_simp
    ring
  have hinit : P 0 = 0 := by
    change diagonal (ν 0) j - ((d:ℝ)-order d*prescribed μ 0 j) = 0
    rw [h0,prescribed_zero]
    unfold diffusivity
    field_simp
    ring
  have hsol := HighMoments.scalar_linear_ode_solution hc hode ht
  rw [hinit,sub_self,mul_zero,add_zero] at hsol
  have heq : diagonal (ν t) j = (d:ℝ)-order d*prescribed μ t j := sub_eq_zero.mp hsol
  rw [heq,prescribed,diffusivity]
  unfold order at hq ⊢
  field_simp
  ring

variable [NeZero d]

private theorem component_eq (hd : 2 ≤ d) (i : Fin d) (b : Bool) (hh : h ∈ Ioc (0:ℝ) 1) :
    component (pair i).start h ((pair i).z b) =
      tagLaw (pair i).start ((pair i).z b) h h := by
  have hp := ((Cloud.tagged_branches (Beams.standard i) hd hh.1 b).1.prob h hh.1.le)
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro φ
  have hφ : Continuous (fun x => φ x) := φ.continuous
  have hc : HasCompactSupport (fun x => φ x) := φ.2
  obtain ⟨B,hb⟩ := hc.exists_bound_of_continuous hφ
  obtain ⟨C,hg⟩ := maxwell_control hd (prescribed_cont (pair i).start)
    (fun _ ht => (Beams.standard i).prescribed_allowed hd ht) h hh.1.le
  exact tendsto_nhds_unique
    ((Cloud.compatible (Beams.standard i) hd b).test_component hh hφ hc)
    (hg.end_limit (dirac_second ((pair i).z b)) hh.1 hφ hb)

/-- Law conditional on the initial sign after the Gaussian smoothing
with contraction factor √(1-h²) and added variance h². -/
def smoothedBranch (i : Fin d) (b : Bool) (h : ℝ) :=
  law (logMix (component (pair i).start h ((pair i).z b)) (Real.sqrt (1-h^2)) (h^2))

omit [NeZero d] in
/-- Squaring the mean removes the sign of the beam. -/
private theorem initial_axis (i j : Fin d) (b : Bool) :
    ((pair i).z b j)^2 = diagonal (pair i).start j := by
  rw [diagonal,rawMoment,integral_pair]
  simp only [pair,Pi.neg_apply,neg_mul_neg]
  cases b <;> simp <;> ring

omit [NeZero d] in
private theorem axis_value (i j : Fin d) :
    diagonal (pair i).start j = if i = j then (d:ℝ) else 0 := by
  rw [← initial_axis i j true]
  by_cases hij : i = j
  · subst j
    simp [pair,tip,e,Real.sq_sqrt (Nat.cast_nonneg d)]
  simp [pair,tip,e,hij]

/-- Conditional variance formula for every coordinate and both signs. -/
theorem conditional_variance (hd : 2 ≤ d) (i j : Fin d) (b : Bool)
    (hh : 0 < h) (h1 : h < 1) :
    diagonal (smoothedBranch i b h) j - (firstMoment (smoothedBranch i b h) j)^2 =
      if i = j then
        1 + ((d:ℝ)-1)*(1-h^2)*Real.exp (-(4*(d:ℝ)/((d:ℝ)-1))*h) -
          d*(1-h^2)*Real.exp (-4*h)
      else 1 - (1-h^2)*Real.exp (-(4*(d:ℝ)/((d:ℝ)-1))*h) := by
  let A := pair i
  let ν := tagLaw A.start (A.z b) h
  have hl : LinearLaw (prescribed A.start) ν :=
    (Cloud.tagged_branches (Beams.standard i) hd hh b).1
  have hz : ν 0 = Measure.dirac (A.z b) :=
    (Cloud.tagged_branches (Beams.standard i) hd hh b).2
  have he : ∫ x, r2 x ∂ν 0 = (d:ℝ) := by
    rw [hz,integral_dirac]
    have hn (x : Space d) : r2 (-x) = r2 x := by simp [r2]
    cases b <;> simp [A,pair,hn,tip_sq]
  have h0 : diagonal (ν 0) j = diagonal A.start j := by
    rw [diagonal,rawMoment,hz,integral_dirac,← pow_two]
    exact initial_axis i j b
  have hm : (firstMoment (ν 0) j)^2 = diagonal A.start j := by
    rw [firstMoment,hz,integral_dirac]
    exact initial_axis i j b
  let r := Real.sqrt (1-h^2)
  have hr : r^2 = 1-h^2 := Real.sq_sqrt (by nlinarith)
  have hs : 0 < h^2 := sq_pos_of_pos hh
  have hp := hl.prob h hh.le
  have hsec := hl.second h hh.le
  have hfirst : firstMoment (law (logMix (ν h) r (h^2))) j = r * firstMoment (ν h) j :=
    (hsec.mixed_first j r hs).value
  have hsecond : diagonal (law (logMix (ν h) r (h^2))) j = r^2 * diagonal (ν h) j + h^2 := by
    simpa only [diagonal,rawMoment,pow_two] using (hsec.mixed_second j r hs).value
  have hexp : (Real.exp (-2*h))^2 = Real.exp (-4*h) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  unfold smoothedBranch
  rw [component_eq hd i b ⟨hh,h1.le⟩,hfirst,hsecond,
    coord_solution (Beams.standard i) hl j hh.le,
    branch_diagonal (Beams.standard i) hl he j h0 hh.le,mul_pow,mul_pow,
    hr,hm,hexp,axis_value]
  unfold thermalFactor relaxationRate order
  split <;> ring

private theorem exp_quadratic {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x^2 := by
  rw [Real.exp_neg,inv_eq_one_div]
  calc
    _ ≤ 1 / (x + 1) := one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp x)
    _ ≤ 1 - x + x^2 := by
      rw [div_le_iff₀ (by positivity : 0 < x+1)]
      nlinarith [show 0 ≤ x^3 by positivity]

/-- The longitudinal variance is quadratic in time, the other variances
are at most linear. Explicit constants suffice for the entropy estimate. -/
theorem conditional_bounds (hd : 2 ≤ d) (i j : Fin d) (b : Bool)
    (hh : 0 < h) (h1 : h < 1) :
    diagonal (smoothedBranch i b h) j - (firstMoment (smoothedBranch i b h) j)^2 ≤
      if i = j then (1 + order d*(relaxationRate d)^2)*h^2
      else (1 + relaxationRate d)*h := by
  have hk := relaxationRate_pos hd
  have hq := order_pos hd
  have he : order d * relaxationRate d = 4*(d:ℝ) := by
    unfold relaxationRate
    field_simp
  have hp : 0 ≤ 1-h^2 := by nlinarith
  rw [conditional_variance hd i j b hh h1]
  split
  · have hb := exp_quadratic (mul_nonneg hk.le hh.le)
    rw [← neg_mul] at hb
    have hb' := mul_le_mul_of_nonneg_left hb (mul_nonneg hq.le hp)
    have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-4*h))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hp)
    have hc : 0 ≤ order d*(relaxationRate d)^2*h^4 := by positivity
    change 1 + order d*(1-h^2)*Real.exp (-(relaxationRate d)*h) -
      d*(1-h^2)*Real.exp (-4*h) ≤ _
    have hq' : order d = (d:ℝ)-1 := rfl
    linear_combination hb' + hl + hc + (1-h^2)*hq' - (1-h^2)*h*he
  · have hl := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(relaxationRate d)*h)) hp
    change 1 - (1-h^2)*Real.exp (-(relaxationRate d)*h) ≤ _
    nlinarith [show 0 ≤ relaxationRate d*h^3 by positivity]

private theorem scalar_expansion {a : ℝ} (ha : 0 < a) (hh : 0 < h)
    (h1 : h < 1) (hsmall : a*h ≤ 1) :
    |(1-h^2)*Real.exp (-a*h) - (1-a*h+(a^2/2-1)*h^2)| ≤
      (a^3 + a + a^2/2)*h^3 := by
  have hp : 0 ≤ 1-h^2 := by nlinarith
  have hu : |-a*h| = a*h := by rw [neg_mul,abs_neg,abs_of_pos (by positivity)]
  have he := Real.exp_bound (n := 3) (hu.trans_le hsmall) (by decide)
  rw [hu] at he
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have he' : |Real.exp (-a*h) - (1-a*h+(a*h)^2/2)| ≤ (a*h)^3 := by
    convert he.trans (show _ ≤ (a*h)^3 by nlinarith [show 0 ≤ (a*h)^3 by positivity]) using 1
    congr 1
    rw [neg_mul]
    ring1
  have hs : |a*h^3-a^2/2*h^4| ≤ (a+a^2/2)*h^3 := by
    apply (abs_sub _ _).trans
    rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h1.le (show 0 ≤ a^2*h^3 by positivity)]
  rw [show (1-h^2)*Real.exp (-a*h) - (1-a*h+(a^2/2-1)*h^2) =
    (1-h^2)*(Real.exp (-a*h) - (1-a*h+(a*h)^2/2)) + (a*h^3-a^2/2*h^4) by ring1]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg hp]
  apply (add_le_add (mul_le_mul_of_nonneg_left he' hp) hs).trans
  nlinarith [show 0 ≤ a^3*h^5 by positivity]

/-- Quantified Taylor remainders in the two variance formulas of Eq. (22).
The smallness restrictions only delimit the neighborhood for the expansion. -/
theorem conditional_expansion (hd : 2 ≤ d) (i j : Fin d) (b : Bool)
    (hh : 0 < h) (h1 : h < 1) (hs : relaxationRate d*h ≤ 1) (ht : 4*h ≤ 1) :
    let V := diagonal (smoothedBranch i b h) j - (firstMoment (smoothedBranch i b h) j)^2
    let k := relaxationRate d
    if i = j then
      |V - (1 + 8*(d:ℝ)/order d)*h^2| ≤
        (order d * (k^3+k+k^2/2) + (d:ℝ)*76)*h^3
    else |V - k*h| ≤ (1+k^2)*h^2 := by
  let k := relaxationRate d
  have hk : 0 < k := relaxationRate_pos hd
  have hq := order_pos hd
  dsimp only
  rw [conditional_variance hd i j b hh h1]
  split
  · have ha := scalar_expansion hk hh h1 hs
    have hb := scalar_expansion (by norm_num : (0:ℝ) < 4) hh h1 ht
    rw [show 1 + ((d:ℝ)-1)*(1-h^2)*Real.exp (-(4*(d:ℝ)/((d:ℝ)-1))*h) -
        d*(1-h^2)*Real.exp (-4*h) - (1 + 8*(d:ℝ)/order d)*h^2 =
        order d*((1-h^2)*Real.exp (-k*h) - (1-k*h+(k^2/2-1)*h^2)) -
        d*((1-h^2)*Real.exp (-4*h) - (1-4*h+(4^2/2-1)*h^2)) by
      unfold k relaxationRate
      unfold order at hq ⊢
      field_simp
      ring1]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul (d:ℝ),abs_of_pos hq,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
    apply (add_le_add (mul_le_mul_of_nonneg_left ha hq.le)
      (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d))).trans
    change _ ≤ (order d*(k^3+k+k^2/2) + (d:ℝ)*76)*h^3
    exact le_of_eq (by ring1)
  · have hv := Real.abs_exp_sub_one_sub_id_le
      (show |-k*h| ≤ 1 by rw [neg_mul,abs_neg,abs_of_pos (by positivity)]; exact hs)
    have hm := Real.exp_le_one_iff.mpr (show -k*h ≤ 0 by nlinarith)
    change |1-(1-h^2)*Real.exp (-k*h) - k*h| ≤ (1+k^2)*h^2
    rw [show 1-(1-h^2)*Real.exp (-k*h)-k*h =
        h^2*Real.exp (-k*h)-(Real.exp (-k*h)-1- -k*h) by ring1]
    apply (abs_sub _ _).trans
    rw [abs_of_pos (show 0 < h^2*Real.exp (-k*h) by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg h)]

end
end Landau.Velocity.Twin
