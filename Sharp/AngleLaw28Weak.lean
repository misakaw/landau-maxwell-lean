module
public import Sharp.AngleLaw28Wave
public import Landau.Clip
public import Landau.Multiplier
public import Landau.LinearLaw
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace AngleLaw28

def cosineWave (k : Space 2) : Space 2 → ℝ := fun v => Real.cos (phase k v)

def cosineCharacteristic (ν : Curve 2) (k : Space 2) (t : ℝ) : ℝ :=
  pairing (ν t) (cosineWave k)

def cosineGenerator (M : ℝ → Space 2) (ν : Curve 2) (k : Space 2) (t : ℝ) : ℝ :=
  pairing (ν t) (backward (M t) (cosineWave k))

theorem phase_sq_bound (k v : Space 2) :
    (phase k v)^2 ≤ (k 0^2+k 1^2)*r2 v := by
  unfold phase r2
  simp only [Fin.sum_univ_two]
  nlinarith [sq_nonneg (k 0*v 1-k 1*v 0)]

theorem cosine_generator_bound (M k : Space 2) (hM : Allowed M) (v : Space 2) :
    |backward M (cosineWave k) v| ≤
      (2+3*(k 0^2+k 1^2))*(1+r2 v) := by
  let K := k 0^2+k 1^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hr2 : 0 ≤ r2 v := r2_nonneg v
  have hphase := phase_sq_bound k v
  have hrotate := phase_sq_bound (rotateFreq k) v
  have hrotK : (rotateFreq k 0)^2+(rotateFreq k 1)^2 = K := by
    simp [rotateFreq,K]
    ring
  have hrotate' : (phase (rotateFreq k) v)^2 ≤ K*r2 v := by
    simpa only [hrotK] using hrotate
  have hphase_abs : |phase k v| ≤ 1+K*r2 v := by
    have hx2 : |phase k v|^2 ≤ K*r2 v := by simpa [sq_abs] using hphase
    nlinarith [sq_nonneg (|phase k v|-(1+K*r2 v))]
  have hpot_non : 0 ≤ ∑ i, M i*(k i)^2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hM.nonneg i) (sq_nonneg _)
  have hki (i : Fin 2) : (k i)^2 ≤ K := by
    fin_cases i <;> dsimp [K] <;> nlinarith [sq_nonneg (k 0),sq_nonneg (k 1)]
  have hpot : ∑ i, M i*(k i)^2 ≤ 2*K := by
    calc
      ∑ i, M i*(k i)^2 ≤ ∑ i, M i*K :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hki i) (hM.nonneg i)
      _ = 2*K := by rw [← Finset.sum_mul,hM.trace]; norm_num
  have hbound :
      |-(phase (rotateFreq k) v)^2*Real.cos (phase k v) +
        2*phase k v*Real.sin (phase k v) -
        (∑ i, M i*(k i)^2)*Real.cos (phase k v)| ≤
        (2+3*K)*(1+r2 v) := by
    have hc : |Real.cos (phase k v)| ≤ 1 := Real.abs_cos_le_one _
    have hs : |Real.sin (phase k v)| ≤ 1 := Real.abs_sin_le_one _
    have h₁ : |-(phase (rotateFreq k) v)^2*Real.cos (phase k v)| ≤ K*r2 v := by
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)]
      calc
        (phase (rotateFreq k) v)^2 * |Real.cos (phase k v)| ≤
            (phase (rotateFreq k) v)^2 :=
              by simpa using mul_le_mul_of_nonneg_left hc (sq_nonneg (phase (rotateFreq k) v))
        _ ≤ K*r2 v := hrotate'
    have h₂ : |2*phase k v*Real.sin (phase k v)| ≤ 2*(1+K*r2 v) := by
      calc
        abs (2*phase k v*Real.sin (phase k v)) =
            2*abs (phase k v)*abs (Real.sin (phase k v)) := by
          rw [abs_mul,abs_mul]; norm_num
        _ ≤ 2*(1+K*r2 v) := by
          calc
            2*abs (phase k v)*abs (Real.sin (phase k v)) ≤
                2*abs (phase k v) := by
              have hprod : abs (phase k v)*abs (Real.sin (phase k v)) ≤
                  abs (phase k v) := by
                have hnon := mul_nonneg (abs_nonneg (phase k v))
                  (sub_nonneg.mpr hs)
                nlinarith
              nlinarith [hprod]
            _ ≤ 2*(1+K*r2 v) := by nlinarith [hphase_abs]
    have h₃ : |(∑ i, M i*(k i)^2)*Real.cos (phase k v)| ≤ 2*K := by
      rw [abs_mul,abs_of_nonneg hpot_non]
      calc
        (∑ i, M i*(k i)^2) * |Real.cos (phase k v)| ≤
            ∑ i, M i*(k i)^2 := by
              simpa using mul_le_mul_of_nonneg_left hc hpot_non
        _ ≤ 2*K := hpot
    have hAB : |-(phase (rotateFreq k) v)^2*Real.cos (phase k v) +
          2*phase k v*Real.sin (phase k v)| ≤
          |-(phase (rotateFreq k) v)^2*Real.cos (phase k v)| +
            |2*phase k v*Real.sin (phase k v)| := abs_add_le _ _
    have hABC : |-(phase (rotateFreq k) v)^2*Real.cos (phase k v) +
          2*phase k v*Real.sin (phase k v) -
          (∑ i, M i*(k i)^2)*Real.cos (phase k v)| ≤
          |-(phase (rotateFreq k) v)^2*Real.cos (phase k v) +
            2*phase k v*Real.sin (phase k v)| +
            |(∑ i, M i*(k i)^2)*Real.cos (phase k v)| := by
      calc
        |-(phase (rotateFreq k) v)^2*Real.cos (phase k v) +
            2*phase k v*Real.sin (phase k v) -
            (∑ i, M i*(k i)^2)*Real.cos (phase k v)| =
            |(-(phase (rotateFreq k) v)^2*Real.cos (phase k v) +
                2*phase k v*Real.sin (phase k v)) +
                (-((∑ i, M i*(k i)^2)*Real.cos (phase k v)))| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ = _ := by rw [abs_neg]
    calc
      _ ≤ |-(phase (rotateFreq k) v)^2*Real.cos (phase k v)| +
          |2*phase k v*Real.sin (phase k v)| +
          |(∑ i, M i*(k i)^2)*Real.cos (phase k v)| := by
        nlinarith [hABC,hAB]
      _ ≤ K*r2 v+2*(1+K*r2 v)+2*K := by nlinarith [h₁,h₂,h₃]
      _ ≤ (2+3*K)*(1+r2 v) := by nlinarith [hr2,hK]
  change |backward M (fun w => Real.cos (phase k w)) v| ≤ _
  rw [backward_cos_wave]
  simpa [K] using hbound

theorem cosine_clip_generator_bound (M k : Space 2) (hM : Allowed M)
    : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (v : Space 2),
      |backward M (clip n (cosineWave k)) v| ≤ C*(1+r2 v) := by
  obtain ⟨Ccut,hCcut⟩ := D_cut_bound (d:=2)
  obtain ⟨Cmult,hCmult⟩ := multiplier_bound 2
  have hcut0 : 0 ≤ Ccut := (abs_nonneg (D 0 (cut 0) 0)).trans (hCcut 0 0 0)
  have hmult0 : 0 ≤ Cmult := (abs_nonneg (multiplier M 0 0)).trans
    (hCmult M hM.nonneg hM.trace 0 0)
  have hcut (n : ℕ) (v : Space 2) : |cut n v| ≤ 1 := by
    rw [abs_of_nonneg (by unfold cut; exact bump.nonneg)]
    unfold cut
    exact bump.le_one
  have hf (v : Space 2) : |cosineWave k v| ≤ 1 := Real.abs_cos_le_one _
  have hD (i : Fin 2) (v : Space 2) : |D i (cosineWave k) v| ≤ |k 0|+|k 1| := by
    change |D i (fun w => Real.cos (phase k w)) v| ≤ _
    rw [D_cos_phase,abs_mul,abs_neg]
    have hk : |k i| ≤ |k 0|+|k 1| := by
      fin_cases i <;> simp
    calc
      abs (Real.sin (phase k v))*abs (k i) ≤ 1*abs (k i) :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
      _ = |k i| := by ring
      _ ≤ |k 0|+|k 1| := hk
  have hback (v : Space 2) := cosine_generator_bound M k hM v
  have hcross (n : ℕ) (v : Space 2) :
      |∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| ≤
      2*Ccut*(|k 0|+|k 1|) := by
    have h := hM.combination (C:=Ccut*(|k 0|+|k 1|)) (fun i => by
      calc
        ‖D i (cut n) v * D i (cosineWave k) v‖ =
            abs (D i (cut n) v)*abs (D i (cosineWave k) v) := by
              simp only [norm_mul, Real.norm_eq_abs]
        _ ≤ Ccut*(|k 0|+|k 1|) := by
          calc
            abs (D i (cut n) v)*abs (D i (cosineWave k) v) ≤
                Ccut*abs (D i (cosineWave k) v) :=
              mul_le_mul_of_nonneg_right (hCcut i n v) (abs_nonneg _)
            _ ≤ Ccut*(|k 0|+|k 1|) :=
              mul_le_mul_of_nonneg_left (hD i v) hcut0)
    calc
      |∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| ≤
          (2:ℝ)*(Ccut*(|k 0|+|k 1|)) := by simpa [Real.norm_eq_abs] using h
      _ = 2*Ccut*(|k 0|+|k 1|) := by ring
  have hwave : ContDiff ℝ ∞ (cosineWave k) := by
    unfold cosineWave phase
    fun_prop
  have hformula (n : ℕ) (v : Space 2) :=
    backward_clip (M:=M) (n:=n) (x:=v) (f:=cosineWave k) hwave
  have hmult (n : ℕ) (v : Space 2) : |multiplier M n v*cosineWave k v| ≤ Cmult := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hf v)).trans
      (hCmult M hM.nonneg hM.trace n v)
  have hsum (n : ℕ) (v : Space 2) :
      |cut n v*backward M (cosineWave k) v + multiplier M n v*cosineWave k v +
        2*∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| ≤
        (2+3*(k 0^2+k 1^2))*(1+r2 v) + Cmult +
          4*Ccut*(|k 0|+|k 1|) := by
    calc
      |cut n v*backward M (cosineWave k) v + multiplier M n v*cosineWave k v +
          2*∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| ≤
          |cut n v*backward M (cosineWave k) v| +
          |multiplier M n v*cosineWave k v| +
          |2*∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| := by
        have htri1 := abs_add_le
          (cut n v*backward M (cosineWave k) v)
          (multiplier M n v*cosineWave k v)
        have htri2 := abs_add_le
          (cut n v*backward M (cosineWave k) v + multiplier M n v*cosineWave k v)
          (2*∑ i, M i*(D i (cut n) v*D i (cosineWave k) v))
        nlinarith [htri1,htri2]
      _ ≤ (2+3*(k 0^2+k 1^2))*(1+r2 v) + Cmult +
            4*Ccut*(|k 0|+|k 1|) := by
        have hcut0v : 0 ≤ cut n v := by unfold cut; exact bump.nonneg
        have hr2v : 0 ≤ r2 v := r2_nonneg v
        have hb0 : 0 ≤ (2+3*(k 0^2+k 1^2))*(1+r2 v) := by positivity
        have hcutterm : |cut n v*backward M (cosineWave k) v| ≤
            (2+3*(k 0^2+k 1^2))*(1+r2 v) := by
          rw [abs_mul,abs_of_nonneg hcut0v]
          calc
            cut n v*|backward M (cosineWave k) v| ≤
                cut n v*((2+3*(k 0^2+k 1^2))*(1+r2 v)) :=
              mul_le_mul_of_nonneg_left (hback v) hcut0v
            _ ≤ 1*((2+3*(k 0^2+k 1^2))*(1+r2 v)) :=
              mul_le_mul_of_nonneg_right (by
                have ht := hcut n v
                rw [abs_of_nonneg hcut0v] at ht
                exact ht) hb0
            _ = _ := by ring
        have hcross' : |2*∑ i, M i*(D i (cut n) v*D i (cosineWave k) v)| ≤
            4*Ccut*(|k 0|+|k 1|) := by
          rw [abs_mul,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
          nlinarith [hcross n v]
        nlinarith [hcutterm, hmult n v, hcross' ]
  have hcoef : 0 ≤ 2+3*(k 0^2+k 1^2)+Cmult+4*Ccut*(|k 0|+|k 1|) := by
    positivity
  refine ⟨2+3*(k 0^2+k 1^2)+Cmult+4*Ccut*(|k 0|+|k 1|),hcoef,?_⟩
  intro n v
  rw [hformula n v]
  have hB : 0 ≤ Cmult+4*Ccut*(|k 0|+|k 1|) := by positivity
  have hr2 := r2_nonneg v
  have hsmall := hsum n v
  simpa [clipCross] using (le_trans hsmall (by nlinarith [hB,hr2]))

#print axioms cosine_clip_generator_bound

end AngleLaw28
end
end Landau.Sharp
