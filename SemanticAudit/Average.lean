module

public import SemanticAudit.PDE
public import SemanticAudit.Direct

@[expose] public section

namespace Article
open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {d : ℕ} {h : V d → ℝ}

private def firstMoment (h : V d → ℝ) (i : Fin d) : ℝ := ∫ w, w i * h w
private def secondMoment (h : V d → ℝ) (i j : Fin d) : ℝ := ∫ w, w i * w j * h w

@[fun_prop] private theorem lengthSq_smooth :
    ContDiff ℝ ∞ (fun v : V d => lengthSq v) := by
  unfold lengthSq
  apply ContDiff.sum
  intro i hi
  exact (contDiff_apply ℝ (F' := fun _ : Fin d => ℝ) i).mul
    (contDiff_apply ℝ (F' := fun _ : Fin d => ℝ) i)

private theorem shiftSquare_integrable (hh : Admissible h) (i : Fin d) (v : V d) :
    Integrable (fun w => (v i - w i)^2 * h w) := by
  have hfirst := (hh.moments i i).1
  have hsecond := (hh.moments i i).2
  have hconstant : Integrable (fun w : V d => (v i)^2 * h w) :=
    hh.2.1.const_mul ((v i)^2)
  have hlinear : Integrable (fun w : V d => (2*v i) * (w i * h w)) :=
    hfirst.const_mul (2*v i)
  convert (hconstant.sub hlinear).add hsecond using 1
  ext w
  dsimp
  ring

private theorem shiftLength_integrable (hh : Admissible h) (v : V d) :
    Integrable (fun w => lengthSq (v-w) * h w) := by
  have hc (k : Fin d) : Integrable (fun w : V d => (v k-w k)^2 * h w) :=
    shiftSquare_integrable hh k v
  have heq : (fun w : V d => lengthSq (v-w) * h w) =
      fun w => ∑ k : Fin d, (v k-w k)^2 * h w := by
    funext w
    unfold lengthSq
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Pi.sub_apply, pow_two]
  rw [heq]
  exact integrable_finsetSum Finset.univ (fun k _ => hc k)

private theorem shiftedLength_integral (hh : Admissible h) (v : V d) :
    (∫ w, lengthSq (v-w) * h w) =
      lengthSq v * mass h - 2 * (∑ k : Fin d, v k * firstMoment h k) + energy h := by
  have hmass : Integrable h := hh.2.1
  have hshift : Integrable (fun w : V d => lengthSq (v-w) * h w) :=
    shiftLength_integrable hh v
  have hbase : Integrable (fun w : V d => lengthSq v * h w) := hmass.const_mul _
  have hsum : Integrable (fun w : V d => ∑ k : Fin d, v k * (w k * h w)) :=
    integrable_finsetSum Finset.univ (fun k _ => (hh.moments k k).1.const_mul (v k))
  have hAminus : Integrable (fun w : V d =>
      lengthSq v * h w - 2 * (∑ k : Fin d, v k * (w k * h w))) :=
    hbase.sub (hsum.const_mul 2)
  have henergy : Integrable (fun w : V d => lengthSq w * h w) := hh.2.2
  have hpoint : (fun w : V d => lengthSq (v-w) * h w) =
      fun w => lengthSq v * h w - 2 * (∑ k : Fin d, v k * (w k * h w)) + lengthSq w * h w := by
    funext w
    unfold lengthSq
    simp only [Pi.sub_apply]
    calc
      (∑ k : Fin d, (v k-w k) * (v k-w k)) * h w =
          ∑ k : Fin d, (v k-w k) * (v k-w k) * h w := Finset.sum_mul ..
      _ = ∑ k : Fin d, ((v k)^2 * h w - 2 * (v k * (w k * h w)) + (w k)^2 * h w) := by
        apply Finset.sum_congr rfl
        intro k hk
        ring
      _ = (∑ k : Fin d, (v k)^2 * h w) -
          2 * (∑ k : Fin d, v k * (w k * h w)) +
          (∑ k : Fin d, (w k)^2 * h w) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = lengthSq v * h w - 2 * (∑ k : Fin d, v k * (w k * h w)) + lengthSq w * h w := by
        simp only [lengthSq, Finset.sum_mul, pow_two]
  rw [hpoint]
  change (∫ w, (lengthSq v * h w - 2 * (∑ k : Fin d, v k * (w k * h w))) +
      lengthSq w * h w) = _
  have hIAdd := integral_add hAminus henergy
  rw [hIAdd]
  rw [integral_sub hbase (hsum.const_mul 2)]
  rw [integral_const_mul]
  rw [integral_const_mul]
  rw [integral_finsetSum _ (fun k _ => (hh.moments k k).1.const_mul (v k))]
  simp_rw [integral_const_mul]
  simp [mass, energy, firstMoment]

private theorem shiftProduct_integrable (hh : Admissible h) (i j : Fin d) (v : V d) :
    Integrable (fun w => (v i-w i) * (v j-w j) * h w) := by
  have hfirstI := (hh.moments i i).1
  have hfirstJ := (hh.moments j j).1
  have hsecond := (hh.moments i j).2
  have hconstant : Integrable (fun w : V d => (v i*v j) * h w) :=
    hh.2.1.const_mul (v i*v j)
  have hcrossI : Integrable (fun w : V d => (v i) * (w j * h w)) :=
    hfirstJ.const_mul (v i)
  have hcrossJ : Integrable (fun w : V d => (v j) * (w i * h w)) :=
    hfirstI.const_mul (v j)
  convert ((hconstant.sub hcrossI).sub hcrossJ).add hsecond using 1
  ext w
  dsimp
  ring

private theorem shiftedProduct_integral (hh : Admissible h) (i j : Fin d) (v : V d) :
    (∫ w, (v i-w i) * (v j-w j) * h w) =
      v i * v j * mass h - v i * firstMoment h j - v j * firstMoment h i +
        secondMoment h i j := by
  have hmass : Integrable h := hh.2.1
  have hfirstI := (hh.moments i i).1
  have hfirstJ := (hh.moments j j).1
  have hsecond := (hh.moments i j).2
  have hbase : Integrable (fun w : V d => (v i*v j) * h w) := hmass.const_mul _
  have hcrossI : Integrable (fun w : V d => (v i) * (w j * h w)) := hfirstJ.const_mul (v i)
  have hcrossJ : Integrable (fun w : V d => (v j) * (w i * h w)) := hfirstI.const_mul (v j)
  have hbaseMinus : Integrable (fun w : V d =>
      ((v i*v j) * h w - (v i) * (w j * h w)) - (v j) * (w i * h w)) :=
    (hbase.sub hcrossI).sub hcrossJ
  have hpoint : (fun w : V d => (v i-w i) * (v j-w j) * h w) =
      fun w => ((v i*v j) * h w - (v i) * (w j * h w) -
        (v j) * (w i * h w)) + w i * w j * h w := by
    funext w
    ring
  rw [hpoint]
  have hIAdd := integral_add hbaseMinus hsecond
  rw [hIAdd]
  change (∫ w, ((v i*v j*h w - v i*(w j*h w)) - v j*(w i*h w))) +
      (∫ w, w i*w j*h w) = _
  have hIminus2 := integral_sub (hbase.sub hcrossI) hcrossJ
  have hIminus1 := integral_sub hbase hcrossI
  have hIminus2' :
      (∫ w, v i*v j*h w - v i*(w j*h w) - v j*(w i*h w)) =
        (∫ w, v i*v j*h w - v i*(w j*h w)) - ∫ w, v j*(w i*h w) := by
    simpa only [Pi.sub_apply] using hIminus2
  have hIminus1' :
      (∫ w, v i*v j*h w - v i*(w j*h w)) =
        (∫ w, v i*v j*h w) - ∫ w, v i*(w j*h w) := by
    simpa only [Pi.sub_apply] using hIminus1
  rw [hIminus2', hIminus1']
  rw [integral_const_mul, integral_const_mul, integral_const_mul]
  simp [mass, firstMoment, secondMoment]

private theorem adrift_formula (hh : Admissible h) (i : Fin d) (v : V d) :
    adrift h i v = v i * mass h - firstMoment h i := by
  have hm : Integrable h := hh.2.1
  have hf := (hh.moments i i).1
  have heq : (fun w : V d => (v i-w i) * h w) = fun w => v i * h w - w i * h w := by
    funext w
    ring
  unfold adrift mass firstMoment
  rw [heq, integral_sub (hm.const_mul (v i)) hf, integral_const_mul]

private theorem adiff_formula (hh : Admissible h) (i j : Fin d) (v : V d) :
    adiff h i j v =
      ((if i = j then 1 else 0) *
        (lengthSq v * mass h - 2 * (∑ k : Fin d, v k * firstMoment h k) + energy h) -
        (v i * v j * mass h - v i * firstMoment h j - v j * firstMoment h i +
          secondMoment h i j)) / (d-1 : ℝ) := by
  have hl := shiftLength_integrable hh v
  have hp := shiftProduct_integrable hh i j v
  have hL := shiftedLength_integral hh v
  have hP := shiftedProduct_integral hh i j v
  have hnum : Integrable (fun w : V d =>
      (if i = j then 1 else 0) * (lengthSq (v-w) * h w) -
        ((v i-w i) * (v j-w j) * h w)) :=
    (hl.const_mul (if i = j then 1 else 0)).sub hp
  have heq : (fun w : V d => a (v-w) i j * h w) = fun w =>
      (d-1 : ℝ)⁻¹ * ((if i = j then 1 else 0) * (lengthSq (v-w) * h w) -
        ((v i-w i) * (v j-w j) * h w)) := by
    funext w
    unfold a
    simp only [Pi.sub_apply]
    ring
  unfold adiff
  rw [heq, integral_const_mul,
    integral_sub (hl.const_mul (if i = j then 1 else 0)) hp,
    integral_const_mul, hL, hP]
  ring

theorem adiff_smooth (hh : Admissible h) (i j : Fin d) :
    ContDiff ℝ ∞ (adiff h i j) := by
  rw [funext fun v => adiff_formula hh i j v]
  fun_prop

theorem adrift_smooth (hh : Admissible h) (i : Fin d) :
    ContDiff ℝ ∞ (adrift h i) := by
  rw [funext fun v => adrift_formula hh i v]
  fun_prop

theorem adiff_integrable (hh : Admissible h) (i j : Fin d) (v : V d) :
    Integrable (fun w => a (v-w) i j * h w) := by
  have hl := shiftLength_integrable hh v
  have hp := shiftProduct_integrable hh i j v
  have hnum : Integrable (fun w : V d =>
      (if i = j then 1 else 0) * (lengthSq (v-w) * h w) -
        ((v i-w i) * (v j-w j) * h w)) := by
    exact (hl.const_mul (if i = j then 1 else 0)).sub hp
  have heq : (fun w : V d => a (v-w) i j * h w) = fun w =>
      ((if i = j then 1 else 0) * (lengthSq (v-w) * h w) -
        ((v i-w i) * (v j-w j) * h w)) / (d-1 : ℝ) := by
    funext w
    unfold a
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  exact hnum.div_const (d-1 : ℝ)

theorem adrift_integrable (hh : Admissible h) (i : Fin d) (v : V d) :
    Integrable (fun w => (v i - w i) * h w) := by
  have hfirst := (hh.moments i i).1
  have hconstant : Integrable (fun w : V d => (v i) * h w) := hh.2.1.const_mul (v i)
  have heq : (fun w : V d => (v i-w i) * h w) =
      fun w => (v i) * h w - w i * h w := by
    funext w
    ring
  rw [heq]
  exact hconstant.sub hfirst

end
end Article
