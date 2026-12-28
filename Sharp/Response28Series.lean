module
public import Sharp.Response28Rate
public import Sharp.Drift28Project
public import Sharp.SmallAxes
public import Sharp.ChordSlopes
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk Landau.Velocity.Atom
open MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Dual
namespace Response28

def alpha (μ : Measure (Space 3)) (k i : Fin 3) (s : ℝ) :=
  Delta.α μ k s (Axial.timeX s) (diffusivity μ k*s) (1/2) i

def hotBase (s : ℝ) :=
  6*Real.exp (-4*s) /
    ((1+Real.exp (-s))*(1+2*Real.exp (-2*s)))

def coldBase (s : ℝ) :=
  3*Real.exp (-6*s) /
    (1+Real.exp (-s)+Real.exp (-2*s)+Real.exp (-3*s)+
      Real.exp (-4*s)+Real.exp (-5*s))

private theorem exp_scaled (s : ℝ) (n : ℕ) :
    Real.exp (-(s*(n:ℝ))) = Real.exp (-s)^n := by
  rw [show -(s*(n:ℝ)) = (n:ℝ)*(-s) by ring]
  exact Real.exp_natCast_mul n (-s)

private theorem exp_neg_scaled (s : ℝ) (n : ℕ) :
    Real.exp (-(n:ℝ)*s) = Real.exp (-s)^n := by
  calc
    Real.exp (-(n:ℝ)*s) = Real.exp ((n:ℝ)*(-s)) := by congr 1; ring
    _ = Real.exp (-s)^n := Real.exp_natCast_mul n (-s)

private theorem exp_scaled_sq (s : ℝ) :
    Real.exp (-2*s)^2 = Real.exp (-4*s) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private theorem exp_neg_linear_deriv (a : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (-a*s)) (-a) 0 := by
  simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (-a)).exp)

private theorem sum_off_eq_others {d : ℕ} (f : Space d) (k : Fin d) :
    (∑ j, if j = k then 0 else f j) = others f k := by
  have hk : f k = ∑ j, (if j = k then f j else 0) := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold others
  rw [hk, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  by_cases hjk : j = k <;> simp [hjk]

private theorem avg_off_eq {d : ℕ} {μ : Measure (Space d)} {k : Fin d} {δ : ℝ}
    (hd : 2 ≤ d) (hs : Standard μ)
    (hδ : diffusivity μ k = δ) :
    avg (fun j => if j = k then 0 else diagonal μ j) =
      order d * δ / (d:ℝ) := by
  have hsum := hs.trace
  have hhot := Small.hot_diff hd hδ
  have hothers : others (diagonal μ) k = order d*δ := by
    unfold others
    rw [hsum, hhot]
    have hdcast : (d:ℝ) = order d + 1 := by unfold order; ring
    rw [hdcast]
    ring
  change (∑ j, (if j = k then 0 else diagonal μ j))/(d:ℝ) = _
  rw [sum_off_eq_others, hothers]

theorem poolJ_hot {d : ℕ} {μ : Measure (Space d)} (hd : 2 ≤ d) (hs : Standard μ) (k : Fin d)
    (δ : ℝ) (hδ : diffusivity μ k = δ) (s : ℝ) :
    Ray.Jpool μ k s k =
      δ*(order d/(d:ℝ))*(Real.exp (-2*s)-Real.exp (-(fast d)*s)) := by
  rw [Ray.Jpool_axis, avg_off_eq hd hs hδ]
  ring

theorem alpha_hot_exact {μ : Measure (Space 3)} (hs : Standard μ) (k : Fin 3) (s : ℝ) :
    alpha μ k k s =
      ((1-Real.exp (-s)) *
        (6*(Real.exp (-4*s)-Real.exp (-6*s)) +
          diffusivity μ k*(6*Real.exp (-6*s)-4*Real.exp (-4*s))) +
        diffusivity μ k*s +
        diffusivity μ k/3*(Real.exp (-2*s)-Real.exp (-5*s))) /
      (1+2*Real.exp (-6*s)-3*Real.exp (-4*s) +
        2*diffusivity μ k*(Real.exp (-4*s)-Real.exp (-6*s))) := by
  let δ := diffusivity μ k
  have hd : 2 ≤ (3:ℕ) := by norm_num
  have hs' : Standard μ := hs
  have hhot := Small.hot_diff hd (show diffusivity μ k = δ by rfl)
  have hJ := poolJ_hot hd hs' k δ (show diffusivity μ k = δ by rfl) s
  have hfast : fast 3 = 5 := by norm_num [fast, order]
  have hord : order 3 = 2 := by norm_num [order]
  have hrate : relaxationRate 3 = 6 := by norm_num [relaxationRate, order]
  simp [alpha, Delta.α, Ray.side]
  unfold clockVarHalf clockVar clockTemp
  rw [hhot, hJ]
  simp_rw [hfast, hord]
  rw [exp_scaled_sq]
  simp [Axial.timeX, thermalFactor, δ, hrate]
  ring_nf

theorem alpha_cold_exact {μ : Measure (Space 3)} (hs : Standard μ) (k i : Fin 3) (hik : i ≠ k)
    (s : ℝ) :
    alpha μ k i s =
      ((1-Real.exp (-s)) *
          (3*Real.exp (-6*s) + diagonal μ i *
            (2*Real.exp (-4*s)-3*Real.exp (-6*s))) +
        diffusivity μ k*s +
        diffusivity μ k/3*(Real.exp (-2*s)-Real.exp (-5*s)) +
        diagonal μ i/2*(Real.exp (-5*s)-Real.exp (-4*s))) /
      (1-Real.exp (-6*s) + diagonal μ i*(Real.exp (-6*s)-Real.exp (-4*s))) := by
  let δ := diffusivity μ k
  have hd : 2 ≤ (3:ℕ) := by norm_num
  have hmean := avg_off_eq hd hs (show diffusivity μ k = δ by rfl)
  have hJ := Ray.Jpool_transverse μ k i hik s
  have hfast : fast 3 = 5 := by norm_num [fast, order]
  have hord : order 3 = 2 := by norm_num [order]
  have hrate : relaxationRate 3 = 6 := by norm_num [relaxationRate, order]
  simp [alpha, Delta.α, Ray.side, hik]
  unfold clockVarHalf clockVar clockTemp
  rw [hJ, hmean]
  simp_rw [hfast, hord]
  unfold meanSq
  rw [exp_scaled_sq]
  simp [Axial.timeX, thermalFactor, δ, hrate]
  ring_nf

theorem hotBase_hasDerivAt_zero : HasDerivAt hotBase (-(13:ℝ)/6) 0 := by
  have hE1 := exp_neg_linear_deriv 1
  have hE2 := exp_neg_linear_deriv 2
  have hE4 := exp_neg_linear_deriv 4
  have hnum : HasDerivAt (fun s : ℝ => 6*Real.exp (-4*s)) (-24) 0 := by
    convert (hE4.const_mul 6) using 1
    norm_num
  have hleft : HasDerivAt (fun s : ℝ => 1+Real.exp (-s)) (-1) 0 := by
    convert hE1.const_add 1 using 1
    norm_num
  have hright : HasDerivAt
      (fun s : ℝ => 1+2*Real.exp (-2*s)) (-4) 0 := by
    convert (hE2.const_mul 2).const_add 1 using 1
    norm_num
  have hden : HasDerivAt
      (fun s : ℝ => (1+Real.exp (-s))*(1+2*Real.exp (-2*s))) (-11) 0 := by
    convert hleft.mul hright using 1
    norm_num
  have hquot := hnum.div hden (by norm_num)
  have hEq : (fun s : ℝ => 6*Real.exp (-4*s)) /
      (fun s => (1+Real.exp (-s))*(1+2*Real.exp (-2*s))) = hotBase := by
    funext s
    simp [hotBase, neg_mul]
  rw [hEq] at hquot
  convert hquot using 1
  norm_num

theorem coldBase_hasDerivAt_zero : HasDerivAt coldBase (-(7:ℝ)/4) 0 := by
  have hE1 := exp_neg_linear_deriv 1
  have hE2 := exp_neg_linear_deriv 2
  have hE3 := exp_neg_linear_deriv 3
  have hE4 := exp_neg_linear_deriv 4
  have hE5 := exp_neg_linear_deriv 5
  have hE6 := exp_neg_linear_deriv 6
  have hnum : HasDerivAt (fun s : ℝ => 3*Real.exp (-6*s)) (-18) 0 := by
    convert (hE6.const_mul 3) using 1
    norm_num
  have hden : HasDerivAt
      (fun s : ℝ => 1+Real.exp (-s)+Real.exp (-2*s)+Real.exp (-3*s)+
        Real.exp (-4*s)+Real.exp (-5*s)) (-15) 0 := by
    convert (((((hE1.const_add 1).add hE2).add hE3).add hE4).add hE5)
      using 1
    · funext s
      simp only [Pi.add_apply, neg_one_mul]
    · norm_num
  have hquot := hnum.div hden (by norm_num)
  have hEq : (fun s : ℝ => 3*Real.exp (-6*s)) /
      (fun s => 1+Real.exp (-s)+Real.exp (-2*s)+Real.exp (-3*s)+
        Real.exp (-4*s)+Real.exp (-5*s)) = coldBase := by
    funext s
    simp [coldBase, neg_mul]
  rw [hEq] at hquot
  convert hquot using 1
  norm_num

theorem hotBase_remainder_slope :
    Tendsto (fun s => (hotBase s-1+(13:ℝ)/6*s)/s)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hzero : hotBase 0-1+(13:ℝ)/6*0 = 0 := by norm_num [hotBase]
  have hderiv : HasDerivAt (fun s => hotBase s-1+(13:ℝ)/6*s) 0 0 := by
    convert (hotBase_hasDerivAt_zero.sub_const 1).add
      ((hasDerivAt_id' (0:ℝ)).const_mul ((13:ℝ)/6)) using 1
    norm_num
  simpa using Chord.first_limit hzero hderiv

theorem coldBase_remainder_slope :
    Tendsto (fun s => (coldBase s-(1:ℝ)/2+(7:ℝ)/4*s)/s)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hzero : coldBase 0-(1:ℝ)/2+(7:ℝ)/4*0 = 0 := by norm_num [coldBase]
  have hderiv : HasDerivAt (fun s => coldBase s-(1:ℝ)/2+(7:ℝ)/4*s) 0 0 := by
    convert (coldBase_hasDerivAt_zero.sub_const ((1:ℝ)/2)).add
      ((hasDerivAt_id' (0:ℝ)).const_mul ((7:ℝ)/4)) using 1
    norm_num
  simpa using Chord.first_limit hzero hderiv

theorem hotBase_sequence_remainder (σ T : ℕ → ℝ)
    (hT : Tendsto T atTop (𝓝[>] (0:ℝ)))
    (hσ : ∀ n, σ n ∈ Ioc (0:ℝ) (T n)) :
    Tendsto (fun n => (hotBase (σ n)-1+(13:ℝ)/6*σ n)/T n)
      atTop (𝓝 0) := by
  have hT0 : Tendsto T atTop (𝓝 (0:ℝ)) := hT.mono_right nhdsWithin_le_nhds
  have hσ0 : Tendsto σ atTop (𝓝 (0:ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT0
      (fun n => le_of_lt (hσ n).1) (fun n => (hσ n).2)
  have hσwithin : Tendsto σ atTop (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hσ0, Filter.Eventually.of_forall fun n => (hσ n).1⟩
  have hrem := hotBase_remainder_slope.comp hσwithin
  have hratio : ∀ᶠ n in atTop, |σ n/T n| ≤ 1 := by
    filter_upwards with n
    have hs := (hσ n).1
    have ht : 0 < T n := lt_of_lt_of_le hs (hσ n).2
    rw [abs_div, abs_of_pos hs, abs_of_pos ht]
    exact (div_le_one ht).2 (hσ n).2
  have hprod : Tendsto (fun n => (σ n/T n) *
      ((hotBase (σ n)-1+(13:ℝ)/6*σ n)/σ n)) atTop (𝓝 0) :=
    bdd_le_mul_tendsto_zero' 1 hratio hrem
  apply hprod.congr'
  filter_upwards with n
  have hs := (hσ n).1
  have ht : 0 < T n := lt_of_lt_of_le hs (hσ n).2
  field_simp [hs.ne', ht.ne']

theorem coldBase_sequence_remainder (σ T : ℕ → ℝ)
    (hT : Tendsto T atTop (𝓝[>] (0:ℝ)))
    (hσ : ∀ n, σ n ∈ Ioc (0:ℝ) (T n)) :
    Tendsto (fun n => (coldBase (σ n)-(1:ℝ)/2+(7:ℝ)/4*σ n)/T n)
      atTop (𝓝 0) := by
  have hT0 : Tendsto T atTop (𝓝 (0:ℝ)) := hT.mono_right nhdsWithin_le_nhds
  have hσ0 : Tendsto σ atTop (𝓝 (0:ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT0
      (fun n => le_of_lt (hσ n).1) (fun n => (hσ n).2)
  have hσwithin : Tendsto σ atTop (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hσ0, Filter.Eventually.of_forall fun n => (hσ n).1⟩
  have hrem := coldBase_remainder_slope.comp hσwithin
  have hratio : ∀ᶠ n in atTop, |σ n/T n| ≤ 1 := by
    filter_upwards with n
    have hs := (hσ n).1
    have ht : 0 < T n := lt_of_lt_of_le hs (hσ n).2
    rw [abs_div, abs_of_pos hs, abs_of_pos ht]
    exact (div_le_one ht).2 (hσ n).2
  have hprod : Tendsto (fun n => (σ n/T n) *
      ((coldBase (σ n)-(1:ℝ)/2+(7:ℝ)/4*σ n)/σ n)) atTop (𝓝 0) :=
    bdd_le_mul_tendsto_zero' 1 hratio hrem
  apply hprod.congr'
  filter_upwards with n
  have hs := (hσ n).1
  have ht : 0 < T n := lt_of_lt_of_le hs (hσ n).2
  field_simp [hs.ne', ht.ne']

end Response28
end Dual
end
end Landau.Sharp
