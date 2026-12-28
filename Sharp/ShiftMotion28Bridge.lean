module
public import Sharp.ShiftMotion28Sample
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {d : ℕ}

namespace Shift
open Chord Chord.Shift

theorem run_unit_state_bound_grid [NeZero d] (hd : 2 ≤ d) (h : ℝ)
    (N m : ℕ) (hm : m ≤ N) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1/2) (hNh : (N:ℝ)*h ≤ 1)
    (i : Fin d) (w : History d) (hw : w.length = m) :
    r2 (run h w (e i)) ≤ Real.exp (gainRate d) := by
  have hle : h ≤ 1 := by linarith
  have hg : 1 ≤ gain d h := gain_ge hd hh0
  have hbase : gain d h ≤ Real.exp (gainRate d*h) := by
    simpa [gain, add_comm, mul_comm] using Real.add_one_le_exp (gainRate d*h)
  have hp := pow_le_pow_left₀ (le_trans (by norm_num) hg) hbase N
  have hpow : gain d h ^ N ≤ Real.exp (gainRate d) := by
    rw [← Real.exp_natCast_mul] at hp
    have hrate := gainRate_nonneg hd
    have htime : gainRate d * ((N:ℝ)*h) ≤ gainRate d := by
      calc
        gainRate d * ((N:ℝ)*h) ≤ gainRate d * 1 := mul_le_mul_of_nonneg_left hNh hrate
        _ = gainRate d := by ring
    exact hp.trans (Real.exp_le_exp.mpr (by nlinarith only [htime]))
  have hpowm : gain d h ^ m ≤ gain d h ^ N :=
    pow_le_pow_right₀ hg (Nat.cast_le.mpr hm)
  have hr := run_r2_le hd h hh0 hle w (e i)
  rw [hw,basis_r2] at hr
  rw [mul_one] at hr
  exact hr.trans (hpowm.trans hpow)

theorem coordError_sixth_grid_bound [NeZero d] (hd : 2 ≤ d)
    (h t : ℝ) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1/2) (N k : ℕ) (hk : k ≤ N)
    (hNh : (N:ℝ)*h ≤ 1) (hkh : (k:ℝ)*h ≤ t) (i j : Fin d) :
    paths d k (fun w => (coordError h i j k w)^6) ≤
      15*(4*(count d/order d)*Real.exp (gainRate d))^3*t^3 := by
  have hstate : ∀ w : History d, w.length ≤ N →
      r2 (run h w (e i)) ≤ Real.exp (gainRate d) := by
    intro w hw
    exact run_unit_state_bound_grid hd h N w.length hw hh0 hh1 hNh i w rfl
  have hm := coordError_sixth_bound h hd hh0 hh1
    (Real.exp (gainRate d)) (Real.exp_nonneg _) i j N hstate k hk
  let A := 4*(count d/order d)*Real.exp (gainRate d)
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg (mul_nonneg (by norm_num)
      (div_nonneg (count_nonneg d) (order_pos hd).le))
      (Real.exp_nonneg (gainRate d))
  calc
    paths d k (fun w => (coordError h i j k w)^6) ≤
        15*(k:ℝ)^3*(4*(h*(count d/order d)*Real.exp (gainRate d)))^3 := by
          simpa using hm
    _ = 15*A^3*((k:ℝ)*h)^3 := by dsimp [A]; ring
    _ ≤ 15*A^3*t^3 := by
          have hp := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) hh0) hkh 3
          exact mul_le_mul_of_nonneg_left hp (by positivity)

theorem coordError_vector_sixth_grid_bound [NeZero d] (hd : 2 ≤ d)
    (h t : ℝ) (hh0 : 0 ≤ h) (hh1 : h ≤ 1/2) (N k : ℕ)
    (hk : k ≤ N) (hNh : (N:ℝ)*h ≤ 1) (hkh : (k:ℝ)*h ≤ t)
    (i : Fin d) :
    paths d k (fun w => r2 (run h w (e i) - (1-2*h)^k • e i)^3) ≤
      15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3*t^3 := by
  have hcoords := fun j => coordError_sixth_grid_bound hd h t hh0 hh1 N k hk hNh hkh i j
  calc
    paths d k (fun w => r2 (run h w (e i) - (1-2*h)^k • e i)^3) ≤
      paths d k (fun w => (d:ℝ)^2 * ∑ j,
        (coordError h i j k w)^6) := by
          apply paths_mono
          intro w hw
          simpa [coordError,r2,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] using
            r2_cube_le_sum_sixth (run h w (e i) - (1-2*h)^k • e i)
    _ = (d:ℝ)^2 * ∑ j, paths d k (fun w => (coordError h i j k w)^6) := by
          rw [(paths d k).mul,(paths d k).sum Finset.univ]
    _ ≤ (d:ℝ)^2 * ∑ j,
          (15*(4*(count d/order d)*Real.exp (gainRate d))^3*t^3) := by
          apply mul_le_mul_of_nonneg_left
          · exact Finset.sum_le_sum fun j hj => hcoords j
          · positivity
    _ = 15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3*t^3 := by
          simp [Finset.sum_const,nsmul_eq_mul]
          ring

theorem one_sub_pow_le_mul {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∀ k : ℕ, 1-c^k ≤ (k:ℝ)*(1-c) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      have hpow : c^k ≤ 1 := pow_le_one₀ hc0 hc1
      have hstep : 1-c^(k+1) = (1-c^k)+c^k*(1-c) := by
        rw [pow_succ]
        ring
      rw [hstep]
      have hmul : c^k*(1-c) ≤ 1-c := by
        exact mul_le_of_le_one_left (sub_nonneg.mpr hc1) hpow
      have hcast : (↑(k+1):ℝ) = (k:ℝ)+1 := by norm_num
      rw [hcast]
      nlinarith only [ih,hmul]

theorem basis_displacement_sixth_grid_bound [NeZero d] (hd : 2 ≤ d)
    (h t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1/2) (N k : ℕ) (hk : k ≤ N)
    (hNh : (N:ℝ)*h ≤ 1) (hkh : (k:ℝ)*h ≤ t) (i : Fin d) :
    paths d k (fun w => r2 (run h w (e i) - e i)^3) ≤
      32*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3 + 64)*t^3 := by
  have hcenter := coordError_vector_sixth_grid_bound hd h t hh0 hh1 N k hk hNh hkh i
  let c := 1-2*h
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  have hdet : 0 ≤ 1-c^k ∧ 1-c^k ≤ 2*(k:ℝ)*h := by
    constructor
    · exact sub_nonneg.mpr (pow_le_one₀ hc0 hc1)
    · have hp := one_sub_pow_le_mul hc0 hc1 k
      dsimp [c] at hp ⊢
      nlinarith only [hp]
  have hdet6 : (1-c^k)^6 ≤ 64*t^3 := by
    have hpow := pow_le_pow_left₀ hdet.1 hdet.2 6
    have hkh0 : 0 ≤ (k:ℝ)*h := mul_nonneg (Nat.cast_nonneg _) hh0
    have htPow : t^6 ≤ t^3 := by
      have ht2 : t^3 ≤ 1 := pow_le_one₀ ht0 ht1
      have ht3 : 0 ≤ t^3 := by positivity
      have hm := mul_nonneg ht3 (sub_nonneg.mpr ht2)
      nlinarith only [hm]
    have hsc : (2*(k:ℝ)*h)^6 ≤ (2*t)^6 := by
      apply pow_le_pow_left₀ (by positivity) _ 6
      nlinarith only [hkh]
    calc
      (1-c^k)^6 ≤ (2*(k:ℝ)*h)^6 := hpow
      _ ≤ 64*t^6 := by nlinarith only [hsc]
      _ ≤ 64*t^3 := by nlinarith only [htPow]
  have hdet_eq : r2 ((c^k-1) • e i)^3 = (1-c^k)^6 := by
    rw [r2_smul,basis_r2]
    ring
  calc
    paths d k (fun w => r2 (run h w (e i) - e i)^3) ≤
      paths d k (fun w => 32*(r2 (run h w (e i)-c^k • e i)^3 +
        r2 ((c^k-1) • e i)^3)) := by
          apply paths_mono
          intro w hw
          have heq : run h w (e i)-e i =
              (run h w (e i)-c^k • e i)+(c^k-1) • e i := by
                ext j
                simp [sub_smul]
          rw [heq]
          have hs := r2_triangle (run h w (e i)-c^k • e i) ((c^k-1) • e i)
          have ha : 0 ≤ r2 (run h w (e i)-c^k • e i) := r2_nonneg _
          have hb : 0 ≤ r2 ((c^k-1) • e i) := r2_nonneg _
          have hcube : (r2 (run h w (e i)-c^k • e i) +
              r2 ((c^k-1) • e i))^3 ≤ 4*(r2 (run h w (e i)-c^k • e i)^3 +
              r2 ((c^k-1) • e i)^3) := by
            have hp := mul_nonneg (add_nonneg ha hb)
              (sq_nonneg (r2 (run h w (e i)-c^k • e i)-r2 ((c^k-1) • e i)))
            nlinarith only [hp]
          have hpow := pow_le_pow_left₀ (r2_nonneg
            (run h w (e i)-c^k • e i+(c^k-1) • e i)) hs 3
          calc
            r2 (run h w (e i)-c^k • e i+(c^k-1) • e i)^3 ≤
                (2*(r2 (run h w (e i)-c^k • e i)+r2 ((c^k-1) • e i)))^3 := hpow
            _ = 8*(r2 (run h w (e i)-c^k • e i)+r2 ((c^k-1) • e i))^3 := by ring
            _ ≤ 32*(r2 (run h w (e i)-c^k • e i)^3+r2 ((c^k-1) • e i)^3) := by nlinarith only [hcube]
    _ = 32*(paths d k (fun w => r2 (run h w (e i)-c^k • e i)^3) +
        paths d k (fun _ => r2 ((c^k-1) • e i)^3)) := by
          rw [(paths d k).mul,(paths d k).add]
    _ ≤ 32*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3*t^3 +
        64*t^3) := by
          apply mul_le_mul_of_nonneg_left (add_le_add hcenter _) (by norm_num)
          rw [(paths d k).const]
          simpa [hdet_eq] using hdet6
    _ = 32*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3 + 64)*t^3 := by ring

theorem run_zero (h : ℝ) (w : History d) : run h w (0:Space d) = 0 := by
  rw [← zero_smul ℝ (0:Space d),run_smul]
  simp

theorem run_sum (h : ℝ) (w : History d) (s : Finset (Fin d))
    (f : Fin d → Space d) :
    run h w (∑ i ∈ s, f i) = ∑ i ∈ s, run h w (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using run_zero h w
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,run_add,ih]

theorem arbitrary_displacement_sixth_grid_bound [NeZero d] (hd : 2 ≤ d)
    (h t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hh0 : 0 ≤ h)
    (hh1 : h ≤ 1/2) (N k : ℕ) (hk : k ≤ N)
    (hNh : (N:ℝ)*h ≤ 1) (hkh : (k:ℝ)*h ≤ t) (v : Space d)
    (hv : r2 v ≤ 1) :
    paths d k (fun w => r2 (run h w v-v)^3) ≤
      32*(d:ℝ)^3*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3 +
        64)*t^3 := by
  let B := 32*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3 + 64)
  have hbasis := fun i => basis_displacement_sixth_grid_bound hd h t ht0 ht1
    hh0 hh1 N k hk hNh hkh i
  have hpath : ∀ w : History d,
      r2 (run h w v-v)^3 ≤ (d:ℝ)^2 * ∑ i, r2 (run h w (e i)-e i)^3 := by
    intro w
    have hvrepr : v = ∑ i, v i • e i := by
      ext j
      simp [Finset.sum_apply,e]
    have hrun : run h w v = ∑ i, v i • run h w (e i) := by
      calc
        run h w v = run h w (∑ i, v i • e i) := congrArg (run h w) hvrepr
        _ = ∑ i, v i • run h w (e i) := by
          rw [run_sum]
          simp_rw [run_smul]
    have hlin : run h w v-v = ∑ i, v i • (run h w (e i)-e i) := by
      ext j
      rw [hrun]
      have hvj : v j = ∑ i, v i * e i j := by
        simpa using congrArg (fun z : Space d => z j) hvrepr
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hvj, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    calc
      r2 (run h w v-v)^3 ≤ (r2 v * ∑ i, r2 (run h w (e i)-e i))^3 := by
        rw [hlin]
        exact pow_le_pow_left₀ (r2_nonneg _) (norm_sum_le v _) 3
      _ ≤ (∑ i, r2 (run h w (e i)-e i))^3 := by
        have hs : 0 ≤ ∑ i, r2 (run h w (e i)-e i) :=
          Finset.sum_nonneg fun i hi => r2_nonneg _
        have hbase := mul_le_of_le_one_left hs hv
        exact pow_le_pow_left₀ (mul_nonneg (r2_nonneg _) hs) hbase 3
      _ ≤ (d:ℝ)^2 * ∑ i, r2 (run h w (e i)-e i)^3 := by
        have hp := pow_sum_le_card_mul_sum_pow
          (s := Finset.univ) (f := fun i : Fin d => r2 (run h w (e i)-e i))
          (fun i hi => r2_nonneg _) 2
        simpa using hp
  calc
    paths d k (fun w => r2 (run h w v-v)^3) ≤
        paths d k (fun w => (d:ℝ)^2 * ∑ i, r2 (run h w (e i)-e i)^3) := by
          apply paths_mono
          intro w hw
          exact hpath w
    _ = (d:ℝ)^2 * ∑ i, paths d k (fun w => r2 (run h w (e i)-e i)^3) := by
          rw [(paths d k).mul,(paths d k).sum Finset.univ]
    _ ≤ (d:ℝ)^2 * ∑ i, B*t^3 := by
          apply mul_le_mul_of_nonneg_left
          · exact Finset.sum_le_sum fun i hi => hbasis i
          · positivity
    _ = 32*(d:ℝ)^3*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3+
        64)*t^3 := by dsimp [B]; simp [Finset.sum_const,nsmul_eq_mul]; ring

theorem sampled_maxwell_displacement_sixth_bound [NeZero d] (hd : 2 ≤ d)
    (M : ℝ → Fin d → ℝ) (hM : ∀ i, Continuous (fun t => M t i))
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (N k : ℕ) (hN : 2 ≤ N)
    (hk : k ≤ N) (hkt : (k:ℝ)/(N:ℝ) ≤ t) (v : Space d)
    (hv : r2 v ≤ 1) :
    (∫ w, (r2 (((maxwellSystem M hM).sample (1/(N:ℝ)) v k w) -
      (maxwellSystem M hM).sample (1/(N:ℝ)) 0 k w-v))^3 ∂toss d) ≤
      32*(d:ℝ)^3*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3+
        64)*t^3 := by
  let δ : ℝ := 1/(N:ℝ)
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hδ0 : 0 ≤ δ := by positivity
  have hδhalf : δ ≤ 1/2 := by
    dsimp [δ]
    apply (div_le_iff₀ hNpos).2
    have hNreal : 2 ≤ (N:ℝ) := by exact_mod_cast hN
    nlinarith
  have hNh : (N:ℝ)*δ ≤ 1 := by dsimp [δ]; field_simp; norm_num
  have hkh : (k:ℝ)*δ ≤ t := by
    simpa [δ, div_eq_mul_inv, mul_comm] using hkt
  have hfun : (fun w : Seed d => (r2 (((maxwellSystem M hM).sample δ v k w)-
      (maxwellSystem M hM).sample δ 0 k w-v))^3) =
      (fun w => r2 (run δ (finiteHistory k w) v-v)^3) := by
    funext w
    have hs := maxwell_sample_diff M hM δ v 0 k w
    simpa [Chord.Shift.run_sub] using congrArg (fun z : Space d => r2 (z-v)^3) hs
  calc
    (∫ w, (r2 (((maxwellSystem M hM).sample δ v k w)-
      (maxwellSystem M hM).sample δ 0 k w-v))^3 ∂toss d) =
      paths d k (fun w => r2 (run δ w v-v)^3) := by
        rw [hfun]
        exact paths_integral (d:=d) k (fun w : History d => r2 (run δ w v-v)^3)
    _ ≤ 32*(d:ℝ)^3*(15*(d:ℝ)^3*(4*(count d/order d)*Real.exp (gainRate d))^3+
        64)*t^3 := by
          exact arbitrary_displacement_sixth_grid_bound hd δ t ht0 ht1 hδ0 hδhalf
            N k hk hNh hkh v hv

end Shift
end
end Landau.Sharp
