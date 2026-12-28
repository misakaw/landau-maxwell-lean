module
public import Sharp.HighLaw28UI
public import Landau.TensorCost
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace HighLaw28

variable {d : ℕ}

def phase (k v : Space d) : ℝ := ∑ i, k i * v i
def cosineWave (k : Space d) : Space d → ℝ := fun v => Real.cos (phase k v)
def sineWave (k : Space d) : Space d → ℝ := fun v => Real.sin (phase k v)

theorem sum_sum_smul (c : ℝ) (f : Fin d → Fin d → ℝ) :
    (∑ i, ∑ j, c * f i j) = c * ∑ i, ∑ j, f i j := by
  calc
    (∑ i, ∑ j, c * f i j) = ∑ i, c * ∑ j, f i j := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum]
    _ = c * ∑ i, ∑ j, f i j := by rw [← Finset.mul_sum]

theorem phase_smooth (k : Space d) : ContDiff ℝ ∞ (phase k) := by
  unfold phase
  fun_prop

theorem D_phase (k : Space d) (i : Fin d) (v : Space d) :
    D i (phase k) v = k i := by
  change D i (fun x : Space d => ∑ j, k j*x j) v = k i
  rw [D_sum i v Finset.univ (fun (j : Fin d) (x : Space d) => k j*x j)
    (fun j _ => contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin d => ℝ) j))]
  calc
    (∑ j, D i (fun x : Space d => k j*x j) v) =
        ∑ j, k j * (if i = j then (1:ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [D_mul i v contDiff_const (contDiff_apply ℝ (fun _ : Fin d => ℝ) j),
        D_const, D_coord]
      ring
    _ = k i := by simp

theorem D_neg (f : Space d → ℝ) (i : Fin d) (v : Space d) :
    D i (fun x => -f x) v = -D i f v := by
  unfold D
  simp

theorem D_cos_phase (k : Space d) (i : Fin d) (v : Space d) :
    D i (cosineWave k) v = -Real.sin (phase k v) * k i := by
  have hp := phase_smooth k
  have h := (Real.hasDerivAt_cos (phase k v)).comp_hasFDerivAt v
    (hp.differentiable (by simp) v).hasFDerivAt
  change fderiv ℝ (Real.cos ∘ phase k) v (e i) = _
  rw [h.fderiv]
  have hdi : (fderiv ℝ (phase k) v) (e i) = k i := D_phase k i v
  change -Real.sin (phase k v) * (fderiv ℝ (phase k) v) (e i) = _
  rw [hdi]

theorem D_sin_phase (k : Space d) (i : Fin d) (v : Space d) :
    D i (sineWave k) v = Real.cos (phase k v) * k i := by
  have hp := phase_smooth k
  have h := (Real.hasDerivAt_sin (phase k v)).comp_hasFDerivAt v
    (hp.differentiable (by simp) v).hasFDerivAt
  change fderiv ℝ (Real.sin ∘ phase k) v (e i) = _
  rw [h.fderiv]
  have hdi : (fderiv ℝ (phase k) v) (e i) = k i := D_phase k i v
  change Real.cos (phase k v) * (fderiv ℝ (phase k) v) (e i) = _
  rw [hdi]

theorem D2_cos_phase (k : Space d) (i j : Fin d) (v : Space d) :
    D i (D j (cosineWave k)) v = -(k i)*(k j)*Real.cos (phase k v) := by
  have hfun : D j (cosineWave k) = fun x => -Real.sin (phase k x) * k j :=
    funext fun x => D_cos_phase k j x
  rw [hfun, D_mul i v (by unfold phase; fun_prop) contDiff_const, D_neg]
  have hsin : D i (fun x => Real.sin (phase k x)) v =
      Real.cos (phase k v)*k i := by
    change D i (sineWave k) v = _
    exact D_sin_phase k i v
  rw [hsin,D_const]
  ring

theorem D2_sin_phase (k : Space d) (i j : Fin d) (v : Space d) :
    D i (D j (sineWave k)) v = -(k i)*(k j)*Real.sin (phase k v) := by
  have hfun : D j (sineWave k) = fun x => Real.cos (phase k x) * k j :=
    funext fun x => D_sin_phase k j x
  rw [hfun, D_mul i v (by unfold phase; fun_prop) contDiff_const]
  have hcos : D i (fun x => Real.cos (phase k x)) v =
      -Real.sin (phase k v)*k i := by
    change D i (cosineWave k) v = _
    exact D_cos_phase k i v
  rw [hcos,D_const]
  ring

def angularFrequency (k v : Space d) : ℝ :=
  (r2 v * r2 k - (phase k v)^2) / order d

theorem phase_sq_bound (k v : Space d) : (phase k v)^2 ≤ r2 k * r2 v := by
  unfold phase r2
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ k v

theorem angularFrequency_nonneg (hd : 2 ≤ d) (k v : Space d) :
    0 ≤ angularFrequency k v := by
  unfold angularFrequency
  exact div_nonneg (sub_nonneg.mpr (by nlinarith [phase_sq_bound k v])) (order_pos hd).le

theorem angularFrequency_le (hd : 2 ≤ d) (k v : Space d) :
    angularFrequency k v ≤ r2 k * r2 v / order d := by
  unfold angularFrequency
  have hq : 0 < order d := order_pos hd
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (phase k v)]) hq.le

/-- The high dimensional rotational loss is the squared projection of `k`
onto the hyperplane perpendicular to `v`, divided by `d-1`. -/
theorem angularFrequency_eq_projection (k v : Space d) :
    angularFrequency k v =
      (r2 k * r2 v - (phase k v)^2) / ((d:ℝ)-1) := by
  unfold angularFrequency order
  ring

theorem backward_cos_wave (hd : 2 ≤ d) (M k : Space d) (v : Space d) :
    Landau.Velocity.backward M (cosineWave k) v =
      -(∑ i, M i*(k i)^2 + angularFrequency k v)*Real.cos (phase k v) +
        2*phase k v*Real.sin (phase k v) := by
  have hw : ContDiff ℝ ∞ (cosineWave k) := by unfold cosineWave phase; fun_prop
  rw [Landau.Velocity.backward_expansion (M := M) (φ := cosineWave k) (v := v) hd hw]
  have hphaseDot : phase k v = Landau.Velocity.vdot v k := by
    unfold phase Landau.Velocity.vdot
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hrot : (∑ i, ∑ j, tensor v i j * (k i * k j)) = angularFrequency k v := by
    calc
      _ = tensorForm v k := rfl
      _ = (r2 v*r2 k-(Landau.Velocity.vdot v k)^2)/order d :=
        Landau.Velocity.tensor_dot v k
      _ = angularFrequency k v := by
        unfold angularFrequency
        rw [← hphaseDot]
  have hdiag : (∑ i, ∑ j, (if i = j then M i else 0) * (k i * k j)) =
      ∑ i, M i * (k i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      (∑ j, (if i = j then M i else 0)*(k i*k j)) =
          (if i = i then M i*(k i*k i) else 0) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji
          simp [Ne.symm hji]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ i))
      _ = M i*(k i)^2 := by simp [pow_two]
  have hdiff : (∑ i, ∑ j, (tensor v i j + if i = j then M i else 0) *
      D i (D j (cosineWave k)) v) =
      -(∑ i, M i*(k i)^2 + angularFrequency k v)*Real.cos (phase k v) := by
    simp_rw [D2_cos_phase]
    have hrot' : (∑ i, ∑ j, tensor v i j * (-(k i)*(k j)*Real.cos (phase k v))) =
        -angularFrequency k v * Real.cos (phase k v) := by
      calc
        _ = ∑ i, ∑ j, (-Real.cos (phase k v)) * (tensor v i j*(k i*k j)) := by
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = -((∑ i, ∑ j, tensor v i j*(k i*k j))*Real.cos (phase k v)) := by
          rw [sum_sum_smul]
          ring
        _ = _ := by rw [hrot]; ring
    have hdiag' : (∑ i, ∑ j, (if i = j then M i else 0) *
        (-(k i)*(k j)*Real.cos (phase k v))) =
        -(∑ i, M i*(k i)^2)*Real.cos (phase k v) := by
      calc
        _ = -((∑ i, ∑ j, (if i = j then M i else 0)*(k i*k j))*Real.cos (phase k v)) := by
          calc
            _ = ∑ i, ∑ j, (-Real.cos (phase k v)) *
                ((if i = j then M i else 0)*(k i*k j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = _ := by rw [sum_sum_smul]; ring
        _ = _ := by rw [hdiag]; ring
    have heq : ∑ i, ∑ j, (tensor v i j + if i = j then M i else 0) *
        (-(k i)*(k j)*Real.cos (phase k v)) =
        (∑ i, ∑ j, tensor v i j * (-(k i)*(k j)*Real.cos (phase k v))) +
          (∑ i, ∑ j, (if i = j then M i else 0) *
            (-(k i)*(k j)*Real.cos (phase k v)) ) := by
      simp only [add_mul, Finset.sum_add_distrib]
    rw [heq, hrot', hdiag']
    ring
  have heuler : (∑ i, v i * D i (cosineWave k) v) =
      -phase k v * Real.sin (phase k v) := by
    simp_rw [D_cos_phase]
    calc
      _ = -Real.sin (phase k v) * (∑ i, v i*k i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        have hdot : (∑ i, v i*k i) = phase k v := by
          unfold phase
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hdot]
        ring
  rw [hdiff, heuler]
  ring

theorem backward_sin_wave (hd : 2 ≤ d) (M k : Space d) (v : Space d) :
    Landau.Velocity.backward M (sineWave k) v =
      -(∑ i, M i*(k i)^2 + angularFrequency k v)*Real.sin (phase k v) -
        2*phase k v*Real.cos (phase k v) := by
  have hw : ContDiff ℝ ∞ (sineWave k) := by unfold sineWave phase; fun_prop
  rw [Landau.Velocity.backward_expansion (M := M) (φ := sineWave k) (v := v) hd hw]
  have hphaseDot : phase k v = Landau.Velocity.vdot v k := by
    unfold phase Landau.Velocity.vdot
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hrot : (∑ i, ∑ j, tensor v i j * (k i * k j)) = angularFrequency k v := by
    calc
      _ = tensorForm v k := rfl
      _ = (r2 v*r2 k-(Landau.Velocity.vdot v k)^2)/order d :=
        Landau.Velocity.tensor_dot v k
      _ = angularFrequency k v := by
        unfold angularFrequency
        rw [← hphaseDot]
  have hdiag : (∑ i, ∑ j, (if i = j then M i else 0) * (k i * k j)) =
      ∑ i, M i * (k i)^2 := by
    apply Finset.sum_congr rfl
    intro i hi
    calc
      (∑ j, (if i = j then M i else 0)*(k i*k j)) =
          (if i = i then M i*(k i*k i) else 0) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j hj hji
          simp [Ne.symm hji]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ i))
      _ = M i*(k i)^2 := by simp [pow_two]
  have hdiff : (∑ i, ∑ j, (tensor v i j + if i = j then M i else 0) *
      D i (D j (sineWave k)) v) =
      -(∑ i, M i*(k i)^2 + angularFrequency k v)*Real.sin (phase k v) := by
    simp_rw [D2_sin_phase]
    have hrot' : (∑ i, ∑ j, tensor v i j * (-(k i)*(k j)*Real.sin (phase k v))) =
        -angularFrequency k v * Real.sin (phase k v) := by
      calc
        _ = -((∑ i, ∑ j, tensor v i j*(k i*k j))*Real.sin (phase k v)) := by
          calc
            _ = ∑ i, ∑ j, (-Real.sin (phase k v)) * (tensor v i j*(k i*k j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = _ := by rw [sum_sum_smul]; ring
        _ = _ := by rw [hrot]; ring
    have hdiag' : (∑ i, ∑ j, (if i = j then M i else 0) *
        (-(k i)*(k j)*Real.sin (phase k v))) =
        -(∑ i, M i*(k i)^2)*Real.sin (phase k v) := by
      calc
        _ = -((∑ i, ∑ j, (if i = j then M i else 0)*(k i*k j))*Real.sin (phase k v)) := by
          calc
            _ = ∑ i, ∑ j, (-Real.sin (phase k v)) *
                ((if i = j then M i else 0)*(k i*k j)) := by
              apply Finset.sum_congr rfl
              intro i hi
              apply Finset.sum_congr rfl
              intro j hj
              ring
            _ = _ := by rw [sum_sum_smul]; ring
        _ = _ := by rw [hdiag]; ring
    have heq : ∑ i, ∑ j, (tensor v i j + if i = j then M i else 0) *
        (-(k i)*(k j)*Real.sin (phase k v)) =
        (∑ i, ∑ j, tensor v i j * (-(k i)*(k j)*Real.sin (phase k v))) +
          (∑ i, ∑ j, (if i = j then M i else 0) *
            (-(k i)*(k j)*Real.sin (phase k v) ) ) := by
      simp only [add_mul, Finset.sum_add_distrib]
    rw [heq, hrot', hdiag']
    ring
  have heuler : (∑ i, v i * D i (sineWave k) v) =
      phase k v * Real.cos (phase k v) := by
    simp_rw [D_sin_phase]
    calc
      _ = Real.cos (phase k v) * (∑ i, v i*k i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by
        have hdot : (∑ i, v i*k i) = phase k v := by
          unfold phase
          exact Finset.sum_congr rfl (fun i _ => by ring)
        rw [hdot]
        ring
  rw [hdiff, heuler]
  ring

end HighLaw28
end
end Landau.Sharp
