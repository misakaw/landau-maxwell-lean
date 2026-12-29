module
public import Sharp.Turn29FrameBase
public import Sharp.Turn29CenterMass
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk Landau.Dynamics Landau.Angular
open MeasureTheory
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

namespace Dual
namespace Turn
namespace Frame

variable {d : ℕ}

private def coldPart (k : Fin d) (z : Space d) : Space d :=
  fun i => if i = k then 0 else z i

private theorem cold_norm (k : Fin d) (z : Space d) :
    dot (coldPart k z) (coldPart k z) =
      ∑ i, if i = k then 0 else (z i)^2 := by
  unfold dot coldPart
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i=k <;> simp [hi, sq]

private theorem missing_wedge (k : Fin d) (z x : Space d) :
    (∑ i, ∑ j, missing k i j * (z i*x j-z j*x i)^2) =
      (∑ i, ∑ j, (coldPart k z i*coldPart k x j-
        coldPart k z j*coldPart k x i)^2) := by
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hi : i = k <;> by_cases hj : j = k <;> by_cases hij : i = j
  all_goals simp [missing, off, star, coldPart, hi, hj, hij]

theorem factor_sum (hd : 2 ≤ d) (k : Fin d) (z x : Space d) :
    (∑ i, ∑ j, missing k i j * factor z x i j) ≤
      4*(order d-1)*(∑ i, if i = k then 0 else (z i)^2) := by
  classical
  let R := r2 x
  let Z := ∑ i, if i = k then 0 else (z i)^2
  have hfirst : (∑ i, ∑ j, missing k i j*((z i)^2+(z j)^2)) =
      2*(order d-1)*Z := by
    have h := Landau.Sharp.Dual.Turn.Center.label_eq
      (k:=k) (l:=1) (p:=fun _ : Fin d => (1:ℝ))
      (hp:=fun _ _ => rfl) z
    simpa [Landau.Sharp.Dual.Turn.Center.pairs,
      Landau.Sharp.Dual.Turn.Center.label,
      Landau.Sharp.Dual.Turn.input, Z,
      Landau.Sharp.Dual.Turn.Center.transverse, add_comm] using h
  have hnonnegZ : 0 ≤ Z := by
    unfold Z
    exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity
  have hmiss := missing_wedge k z x
  have hcontract := Landau.Angular.contract_wedge
    (coldPart k z) (coldPart k x) (coldPart k z) (coldPart k x)
  have hwedge :
      (∑ i, ∑ j, missing k i j*(z i*x j-z j*x i)^2) ≤
        2*Z*R := by
    rw [hmiss]
    have hsum :
        (∑ i, ∑ j, (coldPart k z i*coldPart k x j-
          coldPart k z j*coldPart k x i)^2) =
          2*(dot (coldPart k z) (coldPart k z)*
            dot (coldPart k x) (coldPart k x)-
            dot (coldPart k z) (coldPart k x)^2) := by
      unfold Landau.Angular.contract at hcontract
      change Landau.Angular.half
        (fun i j => Landau.Angular.wedge (coldPart k z) (coldPart k x) i j *
          Landau.Angular.wedge (coldPart k z) (coldPart k x) i j) = _ at hcontract
      unfold Landau.Angular.half at hcontract
      simp only [Landau.Angular.wedge] at hcontract
      rw [Landau.Angular.dot_comm (coldPart k x) (coldPart k z)] at hcontract
      simp only [sq]
      linear_combination 2*hcontract
    rw [hsum, cold_norm]
    have hxle : dot (coldPart k x) (coldPart k x) ≤ R := by
      unfold R r2
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i=k
      · simp [coldPart, hi]
        nlinarith [sq_nonneg (x k)]
      · simp [coldPart, hi, sq]
    nlinarith [sq_nonneg (dot (coldPart k z) (coldPart k x)), hxle, hnonnegZ]
  have hR : 0 ≤ R := by unfold R r2; positivity
  have hcoef : 0 ≤ order d-1 := by
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    unfold order
    linarith
  unfold factor
  simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hdiv : (∑ i, ∑ j, missing k i j *
      ((z i*x j-z j*x i)^2/R)) ≤ 2*Z := by
    by_cases hR0 : R=0
    · have hx0 : x=0 := by
        funext i
        have hi : (x i)^2 ≤ R := by
          unfold R r2
          exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
        rw [hR0] at hi
        exact sq_eq_zero_iff.mp (by nlinarith)
      subst x
      simp [r2, R, coldPart]
      nlinarith [hnonnegZ]
    · have hRp : 0<R := lt_of_le_of_ne hR (Ne.symm hR0)
      have hdivide : (∑ i, ∑ j, missing k i j*(z i*x j-z j*x i)^2)/R ≤ 2*Z :=
        (div_le_iff₀ hRp).2 (by nlinarith [hwedge])
      calc
        _ = (∑ i, ∑ j, missing k i j*(z i*x j-z j*x i)^2)/R := by
          simp_rw [div_eq_mul_inv]
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ ≤ 2*Z := hdivide
  have hdecomp : (∑ i, ∑ j, missing k i j *
      ((z i)^2 + (z j)^2 + (order d-1)*(z i*x j-z j*x i)^2/R)) =
        (∑ i, ∑ j, missing k i j*((z i)^2+(z j)^2)) +
          ∑ i, ∑ j, (order d-1)*(missing k i j*((z i*x j-z j*x i)^2/R)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  calc
    (∑ i, ∑ j, missing k i j *
        ((z i)^2 + (z j)^2 + (order d-1)*(z i*x j-z j*x i)^2/R)) ≤
      2*(order d-1)*Z + (order d-1)*(2*Z) := by
        rw [hdecomp, hfirst]
        have hdiv' : (∑ i, ∑ j,
            (order d-1)*(missing k i j*((z i*x j-z j*x i)^2/R))) ≤
            (order d-1)*(2*Z) := by
          simpa [Finset.mul_sum] using mul_le_mul_of_nonneg_left hdiv hcoef
        simpa [add_comm] using add_le_add_left hdiv' (2*(order d-1)*Z)
    _ = 4*(order d-1)*Z := by ring
    _ = ∑ i, 4*(order d-1)*(if i=k then 0 else (z i)^2) := by
      rw [← Finset.mul_sum]

end Frame
end Turn
end Dual
end
end Landau.Sharp
