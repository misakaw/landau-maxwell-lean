module
public import Sharp.OffsetBound
public import Sharp.CostWitness

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem trace_axis {d : ℕ} {ν : Curve d} {t : ℝ} (hv : MomentFlow ν) (ht : 0<t)
    (n : ℕ) (hm : MinDiffusion (ν 0) (1/2))
    (h : Regular (flowLog ν (regR n) (regS n) t)) :
    scale t * (∑ j, info (flowLog ν (regR n) (regS n) t) j) ≤
      (d:ℝ) * (1 + 4*(1/order d)*(1-scale t)) := by
  have hd := hv.dim
  have hqpos : 0 < order d := order_pos hd
  have hqne : order d ≠ 0 := hqpos.ne'
  have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let U := flowLog ν (regR n) (regS n)
  let M := flowCoeff ν (regR n) (regS n)
  let I := fun j : Fin d => info (U t) j
  let T := sourceTemperature ν n
  let q := order d
  let R := thermalFactor d t
  let u := Real.exp (-2*t)
  let s := scale t
  have hq : q = (d:ℝ)-1 := rfl
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := by
    dsimp [u]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hsrel : s = 1-u := by simp [s,u,scale]
  have hsu : s+u=1 := by linarith [hsrel]
  obtain ⟨hT,htr,_,_⟩ := physical_signed_source hd hv ht.le n h
  let r := regR n
  let z := regS n
  have hrs : Rescaling r z := rescaling_reg n
  have hMformula (i : Fin d) :
      M t i = 1+R*(1-T i)/q := by
    change r^2 * diffusivity (ν t) i + z = _
    rw [hv.prescribed_eq ht.le]
    unfold prescribed diffusivity T sourceTemperature thermalFactor
    have horder : order d = q := rfl
    rw [horder]
    have hdq : (d:ℝ)=q+1 := by linarith [hq]
    dsimp [R, thermalFactor]
    rw [hdq]
    field_simp [show q ≠ 0 from hqne]
    linear_combination (q + Real.exp (-(relaxationRate d * t))) * (hrs.2.2)
  have hrot : 0 ≤ Rotation.vMean (U t)/q := by
    apply div_nonneg
    · exact div_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => energy_nonneg _ _)
        (by norm_num)
    · exact hqpos.le
  have hsumM : (∑ j, M t j*I j) ≤ along M U t+(d:ℝ) := by
    change (∑ j, M t j*I j) ≤ Rotation.vMean (U t)/q + (∑ j, M t j*I j) - (d:ℝ)+(d:ℝ)
    linarith only [hrot]
  have hval : sliceValue ν n t ≤ (d:ℝ)+3 := by
    have hb := offset_bounds hd
    exact (sliceValue_le hv ht n).trans (hb.2.1.trans (by linarith [hb.2.2]))
  have hlink : s=u*(Real.exp (2*t)-1) := by
    dsimp [s,u,scale]
    rw [mul_sub,mul_one]
    have hcancel : Real.exp (-2*t)*Real.exp (2*t)=1 := by
      rw [← Real.exp_add]
      rw [show -2*t+2*t=0 by ring,Real.exp_zero]
    rw [hcancel]
  have hsY : s*along M U t ≤ u*((d:ℝ)+3) := by
    rw [hlink,mul_assoc]
    exact mul_le_mul_of_nonneg_left hval hu0.le
  have hsM : s*(∑ j, M t j*I j) ≤ (d:ℝ)+3*u := by
    have hmle := mul_le_mul_of_nonneg_left hsumM (show 0 ≤ s from (scale_range ht).1.le)
    have hse : (s+u)*(d:ℝ)=1*(d:ℝ) := by rw [hsu]
    linarith only [hmle,hsY,hse]
  have haxes (i : Fin d) : s*I i ≤ 1+u := by
    have ha : s*(s+1/2*u)*I i ≤ 1 := physical_axes hv hm t ht n i
    have hbpos : 0 < s+(1/2)*u := add_pos_of_pos_of_nonneg (scale_range ht).1 (by positivity)
    apply le_of_mul_le_mul_right _ hbpos
    rw [mul_right_comm s (I i)]
    exact ha.trans (by rw [hsrel];nlinarith)
  have hw : ∑ i, T i*(s*I i) ≤ (d:ℝ)*(1+u) := by
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (haxes i) (hT i)).trans ?_
    rw [← Finset.sum_mul]
    change (∑ i, T i) = (d:ℝ) at htr
    rw [htr]
  let c := R/q
  have hsumrel : (1+c)*(s*∑ i, I i) = s*(∑ i, M t i*I i) + c*(∑ i, T i*(s*I i)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hMformula i]
    unfold c
    ring
  have hc : 0 ≤ c := div_nonneg (thermalFactor_pos d t).le hqpos.le
  have hc' : c ≤ 1/q := div_le_div_of_nonneg_right (thermalFactor_le hd ht.le) hqpos.le
  have hq' : 0 < q := hqpos
  have hN : 1 ≤ (1/q)*(d:ℝ) := by field_simp; linarith only [hq]
  have he : 1-scale t = u := by unfold scale u; ring
  rw [he]
  change s*(∑ i, I i) ≤ (d:ℝ)*(1+4*(1/q)*u)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+c)
  rw [hsumrel]
  apply (add_le_add hsM (mul_le_mul_of_nonneg_left hw hc)).trans
  linarith only [mul_le_mul_of_nonneg_right hc' (mul_nonneg hdpos.le hu0.le),
    mul_le_mul_of_nonneg_right hN hu0.le,
    mul_nonneg hc (mul_nonneg (mul_nonneg (show 0 ≤ 1/q by positivity) hdpos.le) hu0.le)]

#print axioms trace_axis

end
end Landau.Sharp
