module
public import Sharp.TraceAxis

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem full_trace {d : ℕ} {ν : Curve d} {t : ℝ} (hv : MomentFlow ν) (ht : 0 < t)
    (n : ℕ) (h : Regular (flowLog ν (regR n) (regS n) t)) :
    scale t ^ 2 * (∑ j, info (flowLog ν (regR n) (regS n) t) j) ≤
      (d : ℝ) * (scale t + (1 / order d) * (1 - scale t) *
        (3 * scale t + (1 - scale t) ^ 2)) := by
  have hd := hv.dim
  have hqpos : 0 < order d := order_pos hd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  let U := flowLog ν (regR n) (regS n)
  let M := flowCoeff ν (regR n) (regS n)
  let I := fun j : Fin d => info (U t) j
  let T := sourceTemperature ν n
  let q := order d
  let R := thermalFactor d t
  let u := Real.exp (-2 * t)
  let s := scale t
  have hqrel : q = (d : ℝ) - 1 := by rfl
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ 1 := by
    dsimp [u]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hsrel : s = 1 - u := by simp [s, u, scale]
  have hsu : s + u = 1 := by linarith [hsrel]
  obtain ⟨hT, htr, _, _⟩ := physical_signed_source hd hv ht.le n h
  let r := regR n
  let z := regS n
  have hrs : Rescaling r z := rescaling_reg n
  have hMformula (i : Fin d) : M t i = 1 + R * (1 - T i) / q := by
    change r ^ 2 * diffusivity (ν t) i + z = _
    rw [hv.prescribed_eq ht.le]
    unfold prescribed diffusivity T sourceTemperature thermalFactor
    have horder : order d = q := rfl
    rw [horder]
    have hdq : (d : ℝ) = q + 1 := by linarith [hqrel]
    dsimp [R, thermalFactor]
    rw [hdq]
    field_simp [show q ≠ 0 from hqpos.ne']
    linear_combination (q + Real.exp (-(relaxationRate d * t))) * hrs.2.2
  have hrot : 0 ≤ Rotation.vMean (U t) / q := by
    apply div_nonneg
    · exact div_nonneg
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => energy_nonneg _ _)
        (by norm_num)
    · exact hqpos.le
  have hsumM : (∑ j, M t j * I j) ≤ along M U t + (d : ℝ) := by
    change (∑ j, M t j * I j) ≤ Rotation.vMean (U t) / q +
      (∑ j, M t j * I j) - (d : ℝ) + (d : ℝ)
    linarith only [hrot]
  have hval : sliceValue ν n t ≤ (d : ℝ) + 3 := by
    have hb := offset_bounds hd
    exact (sliceValue_le hv ht n).trans (hb.2.1.trans (by linarith [hb.2.2]))
  have hlink : s = u * (Real.exp (2 * t) - 1) := by
    dsimp [s, u, scale]
    rw [mul_sub, mul_one]
    have hcancel : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add, show -2 * t + 2 * t = 0 by ring, Real.exp_zero]
    rw [hcancel]
  have hsY : s * along M U t ≤ u * ((d : ℝ) + 3) := by
    rw [hlink, mul_assoc]
    exact mul_le_mul_of_nonneg_left hval hu0.le
  have hsM : s * (∑ j, M t j * I j) ≤ (d : ℝ) + 3 * u := by
    have hmle := mul_le_mul_of_nonneg_left hsumM (show 0 ≤ s from (scale_range ht).1.le)
    have hse : (s + u) * (d : ℝ) = 1 * (d : ℝ) := by rw [hsu]
    linarith only [hmle, hsY, hse]
  have haxes (i : Fin d) : s ^ 2 * I i ≤ 1 := by
    have ha := physical_axes hv (min_zero hv) t ht n i
    rw [zero_mul, add_zero, ← pow_two] at ha
    exact ha
  have haxes' (i : Fin d) : s * I i ≤ 1 / s := by
    apply (le_div_iff₀ (scale_range ht).1).2
    calc
      s * I i * s = s ^ 2 * I i := by ring
      _ ≤ 1 := haxes i
  have hB : (∑ i, T i * (s * I i)) ≤ (d : ℝ) / s := by
    calc
      (∑ i, T i * (s * I i)) ≤ ∑ i, T i * (1 / s) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (haxes' i) (hT i)
      _ = (d : ℝ) / s := by rw [← Finset.sum_mul, htr]; ring
  let c := R / q
  have hsumrel : (1 + c) * (s * ∑ i, I i) =
      s * (∑ i, M t i * I i) + c * (∑ i, T i * (s * I i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [hMformula i]
    unfold c
    ring
  have hc : 0 ≤ c := div_nonneg (thermalFactor_pos d t).le hqpos.le
  have hc' : c ≤ u ^ 2 / q := by
    have hR : R ≤ u ^ 2 := by
      simpa [R, u, s, scale, hsrel] using thermalFactor_le_sq hd t ht.le
    dsimp [c, q]
    exact div_le_div_of_nonneg_right hR (order_pos hd).le
  have hbound : (1 + c) * (s ^ 2 * ∑ i, I i) ≤
      (d : ℝ) * s + 3 * u * s + c * (d : ℝ) := by
    rw [show (1 + c) * (s ^ 2 * ∑ i, I i) = s * ((1 + c) * (s * ∑ i, I i)) by ring,
      hsumrel]
    have hB' : c * s * (∑ i, T i * (s * I i)) ≤ c * (d : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hB (mul_nonneg hc (scale_range ht).1.le)
      calc
        c * s * (∑ i, T i * (s * I i)) ≤ c * s * ((d : ℝ) / s) := by simpa [mul_assoc] using h
        _ = c * (d : ℝ) := by
          dsimp [s]
          field_simp [(scale_range ht).1.ne']
    calc
      s * (s * (∑ j, M t j * I j) + c * (∑ i, T i * (s * I i))) =
          s * (s * (∑ j, M t j * I j)) + c * s * (∑ i, T i * (s * I i)) := by ring
      _ ≤ s * ((d : ℝ) + 3 * u) + c * (d : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hsM (scale_range ht).1.le) hB'
      _ = (d : ℝ) * s + 3 * u * s + c * (d : ℝ) := by ring
  let G := (d : ℝ) * (s + (1 / q) * u * (3 * s + u ^ 2))
  have hextra : c * (d : ℝ) * u ≤ (d : ℝ) * u ^ 3 / q := by
    calc
      c * (d : ℝ) * u = c * ((d : ℝ) * u) := by ring
      _ ≤ (u ^ 2 / q) * ((d : ℝ) * u) :=
        mul_le_mul_of_nonneg_right hc' (mul_nonneg (by positivity : 0 ≤ (d : ℝ)) hu0.le)
      _ = (d : ℝ) * u ^ 3 / q := by field_simp [hqpos.ne']
  have hcomp : (d : ℝ) * s + 3 * u * s + c * (d : ℝ) ≤ (1 + c) * G := by
    have hiden : (1 + c) * G - ((d : ℝ) * s + 3 * u * s + c * (d : ℝ)) =
        3 * u * s / q + ((d : ℝ) * u ^ 3 / q - c * (d : ℝ) * u) +
          c * (d : ℝ) * u / q * (3 * s + u ^ 2) := by
      dsimp [G]
      rw [hqrel]
      have huScale : u = 1 - s := by linarith [hsrel]
      simp_rw [huScale]
      have hdqpos : 0 < (d : ℝ) - 1 := by rw [← hqrel]; exact hqpos
      field_simp [hdqpos.ne']
      ring_nf
    have hspos : 0 < s := (scale_range ht).1
    have hpos1 : 0 ≤ 3 * u * s / q := by positivity
    have hpos2 : 0 ≤ c * (d : ℝ) * u / q * (3 * s + u ^ 2) := by
      apply mul_nonneg
      · apply div_nonneg
        · positivity
        · exact hqpos.le
      · exact add_nonneg (mul_nonneg (by norm_num) hspos.le) (sq_nonneg _)
    have hpos3 : 0 ≤ (d : ℝ) * u ^ 3 / q - c * (d : ℝ) * u := by
      linarith [hextra]
    have hgap : 0 ≤ (1 + c) * G - ((d : ℝ) * s + 3 * u * s + c * (d : ℝ)) := by
      rw [hiden]
      exact add_nonneg (add_nonneg hpos1 hpos3) hpos2
    linarith [hgap]
  have hfactor : 0 < 1 + c := by linarith
  apply le_of_mul_le_mul_left _ hfactor
  calc
    (1 + c) * (s ^ 2 * ∑ i, I i) ≤ (1 + c) * G := hbound.trans hcomp
    _ = (1 + c) * ((d : ℝ) * (s + (1 / q) * u * (3 * s + (1 - s) ^ 2))) := by
      congr 1
      dsimp [G]
      have huScale : u = 1 - s := by linarith [hsrel]
      rw [huScale]
    _ = (1 + c) * ((d : ℝ) * (scale t + (1 / order d) * (1 - scale t) *
        (3 * scale t + (1 - scale t) ^ 2))) := by
      congr 1
      dsimp [s, q]
      have huScale : u = 1 - scale t := by simp [u, scale]
      rw [huScale]

end
end Landau.Sharp
