module
public import Sharp.Response28Series
public import Sharp.SmallAxes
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
namespace Limits

def hotN0 (s : ℝ) := (1-Real.exp (-s))*6*(Real.exp (-4*s)-Real.exp (-6*s))
def hotN1 (s : ℝ) := (1-Real.exp (-s))*(6*Real.exp (-6*s)-4*Real.exp (-4*s)) +
  s+(Real.exp (-2*s)-Real.exp (-5*s))/3
def hotC (s : ℝ) := 1+2*Real.exp (-6*s)-3*Real.exp (-4*s)
def hotV (s : ℝ) := 2*(Real.exp (-4*s)-Real.exp (-6*s))
def hotG (s : ℝ) := hotN1 s-hotBase s*hotV s
def hotCderiv (s : ℝ) := 12*(Real.exp (-4*s)-Real.exp (-6*s))

def coldN0 (s : ℝ) := (1-Real.exp (-s))*3*Real.exp (-6*s)
def coldL (s : ℝ) := s+(Real.exp (-2*s)-Real.exp (-5*s))/3
def coldNdiag (s : ℝ) := (1-Real.exp (-s))*(2*Real.exp (-4*s)-3*Real.exp (-6*s))+
  (Real.exp (-5*s)-Real.exp (-4*s))/2
def coldC (s : ℝ) := 1-Real.exp (-6*s)
def coldV (s : ℝ) := Real.exp (-4*s)-Real.exp (-6*s)
def coldK (s : ℝ) := coldNdiag s-coldBase s*(Real.exp (-6*s)-Real.exp (-4*s))

private theorem exp_neg_scaled (s : ℝ) (n : ℕ) :
    Real.exp (-(n:ℝ)*s) = Real.exp (-s)^n := by
  calc
    Real.exp (-(n:ℝ)*s) = Real.exp ((n:ℝ)*(-s)) := by congr 1; ring
    _ = Real.exp (-s)^n := Real.exp_natCast_mul n (-s)

private theorem exp_nat_multiple (s : ℝ) (n : ℕ) :
    Real.exp (-((n:ℝ)*s)) = Real.exp (-s)^n := by
  calc
    Real.exp (-((n:ℝ)*s)) = Real.exp (-(n:ℝ)*s) := by congr 1; ring
    _ = Real.exp (-s)^n := exp_neg_scaled s n

private theorem exp_linear_deriv_at (a s : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-a*t)) (-a*Real.exp (-a*s)) s := by
  apply HasDerivAt.congr_deriv (((hasDerivAt_id' s).const_mul (-a)).exp)
  ring

private theorem smooth_quadratic_limit {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (h0 : f 0 = 0) (h'0 : deriv f 0 = 0) :
    Tendsto (fun s => f s/s^2) (𝓝[>] (0:ℝ))
      (𝓝 (deriv (deriv f) 0/2)) := by
  have hd (s : ℝ) : HasDerivAt f (deriv f s) s :=
    ((hf.differentiable (by norm_num : (2:ℕ∞ω) ≠ 0)).differentiableAt).hasDerivAt
  have hd0 : deriv f 0 = 0 := h'0
  have hdd : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    ((hf.differentiable_deriv_two).differentiableAt).hasDerivAt
  have hc : HasDerivAt (deriv f) (2*(deriv (deriv f) 0/2)) 0 := by
    apply HasDerivAt.congr_deriv hdd
    ring
  exact Chord.quadratic_limit h0 hd hd0 hc

theorem alpha_hot_decomposition {μ : Measure (Space 3)} (hs : Standard μ)
    (k : Fin 3) (s : ℝ) :
    alpha μ k k s =
      (hotN0 s + diffusivity μ k*hotN1 s) /
        (hotC s+diffusivity μ k*hotV s) := by
  rw [Response28.alpha_hot_exact hs k s]
  unfold hotN0 hotN1 hotC hotV
  ring

theorem alpha_cold_decomposition {μ : Measure (Space 3)} (hs : Standard μ)
    (k i : Fin 3) (hik : i ≠ k) (s : ℝ) :
    alpha μ k i s =
      (coldN0 s+diffusivity μ k*coldL s+diagonal μ i*coldNdiag s) /
        (coldC s-diagonal μ i*coldV s) := by
  rw [Response28.alpha_cold_exact hs k i hik s]
  unfold coldN0 coldL coldNdiag coldC coldV
  ring

theorem hotN0_eq_base_mul_C (s : ℝ) : hotN0 s = hotBase s*hotC s := by
  have h2 : Real.exp (-2*s) = Real.exp (-s)^2 := by
    simpa using exp_neg_scaled s 2
  have h4 : Real.exp (-4*s) = Real.exp (-s)^4 := by
    simpa using exp_neg_scaled s 4
  have h6 : Real.exp (-6*s) = Real.exp (-s)^6 := by
    simpa using exp_neg_scaled s 6
  unfold hotN0 hotBase hotC
  rw [h2, h4, h6]
  have hd : (1+Real.exp (-s))*(1+2*Real.exp (-s)^2) ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem coldN0_eq_base_mul_C (s : ℝ) : coldN0 s = coldBase s*coldC s := by
  have h2 : Real.exp (-2*s) = Real.exp (-s)^2 := by
    simpa using exp_neg_scaled s 2
  have h3 : Real.exp (-3*s) = Real.exp (-s)^3 := by
    simpa using exp_neg_scaled s 3
  have h4 : Real.exp (-4*s) = Real.exp (-s)^4 := by
    simpa using exp_neg_scaled s 4
  have h5 : Real.exp (-5*s) = Real.exp (-s)^5 := by
    simpa using exp_neg_scaled s 5
  have h6 : Real.exp (-6*s) = Real.exp (-s)^6 := by
    simpa using exp_neg_scaled s 6
  unfold coldN0 coldBase coldC
  rw [h2, h3, h4, h5, h6]
  have hd : 1+Real.exp (-s)+Real.exp (-s)^2+Real.exp (-s)^3+
      Real.exp (-s)^4+Real.exp (-s)^5 ≠ 0 := by positivity
  field_simp [hd]
  ring

theorem hotC_hasDerivAt (s : ℝ) : HasDerivAt hotC (hotCderiv s) s := by
  have he6 := exp_linear_deriv_at 6 s
  have he4 := exp_linear_deriv_at 4 s
  have h : HasDerivAt
      (fun t : ℝ => 1+2*Real.exp (-6*t)-3*Real.exp (-4*t))
      (12*(Real.exp (-4*s)-Real.exp (-6*s))) s := by
    convert ((he6.const_mul 2).sub (he4.const_mul 3)).const_add 1 using 1
    · funext t
      dsimp
      ring
    · ring
  exact h

theorem hotC_quadratic_limit :
    Tendsto (fun s => hotC s/s^2) (𝓝[>] (0:ℝ)) (𝓝 12) := by
  have hz : hotC 0 = 0 := by norm_num [hotC]
  have hg0 : hotCderiv 0 = 0 := by norm_num [hotCderiv]
  have hsecond : HasDerivAt hotCderiv 24 0 := by
    have he4 := exp_linear_deriv_at 4 0
    have he6 := exp_linear_deriv_at 6 0
    change HasDerivAt (fun s => 12*(Real.exp (-4*s)-Real.exp (-6*s))) 24 0
    apply HasDerivAt.congr_deriv ((he4.sub he6).const_mul 12)
    norm_num
  have hsecond' : HasDerivAt hotCderiv (2*12) 0 := by
    apply HasDerivAt.congr_deriv hsecond
    norm_num
  have h := Chord.quadratic_limit hz (fun s => hotC_hasDerivAt s) hg0 hsecond'
  simpa using h

theorem hotG_contDiff : ContDiff ℝ 2 hotG := by
  have hd (s : ℝ) :
      (1+Real.exp (-s))*(1+2*Real.exp (-2*s)) ≠ 0 := by positivity
  unfold hotG hotN1 hotV Response28.hotBase
  fun_prop (disch := first | exact hd | positivity)

theorem hotG_deriv_zero : deriv hotG 0 = 0 := by
  have he1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1) 0 := by
    simpa using exp_linear_deriv_at 1 0
  have hA : HasDerivAt (fun s : ℝ => 1-Real.exp (-s)) 1 0 := by
    apply HasDerivAt.congr_deriv
      ((hasDerivAt_const 0 (1:ℝ)).sub he1)
    norm_num
  have hB : HasDerivAt
      (fun s : ℝ => 6*Real.exp (-6*s)-4*Real.exp (-4*s)) (-20) 0 := by
    convert (((exp_linear_deriv_at 6 0).const_mul 6).sub
      ((exp_linear_deriv_at 4 0).const_mul 4)) using 1
    norm_num
  have hL : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id 0
  have hTail : HasDerivAt
      (fun s : ℝ => (Real.exp (-2*s)-Real.exp (-5*s))/3) 1 0 := by
    apply HasDerivAt.congr_deriv
      ((exp_linear_deriv_at 2 0).sub (exp_linear_deriv_at 5 0) |>.div_const 3)
    norm_num
  have hN : HasDerivAt hotN1 4 0 := by
    unfold hotN1
    apply HasDerivAt.congr_deriv ((hA.mul hB).add hL |>.add hTail)
    norm_num
  have hV : HasDerivAt hotV 4 0 := by
    unfold hotV
    apply HasDerivAt.congr_deriv ((exp_linear_deriv_at 4 0).sub
      (exp_linear_deriv_at 6 0) |>.const_mul 2)
    norm_num
  have hbase0 : hotBase 0 = 1 := by norm_num [Response28.hotBase]
  have hV0 : hotV 0 = 0 := by norm_num [hotV]
  have hprod : HasDerivAt (fun s : ℝ => hotBase s*hotV s) 4 0 := by
    apply HasDerivAt.congr_deriv (Response28.hotBase_hasDerivAt_zero.mul hV)
    simp [hbase0, hV0]
  have hG : HasDerivAt hotG 0 0 := by
    unfold hotG
    apply HasDerivAt.congr_deriv (hN.sub hprod)
    norm_num
  exact hG.deriv

theorem hotG_quadratic_limit :
    Tendsto (fun s => hotG s/s^2) (𝓝[>] (0:ℝ))
      (𝓝 (deriv (deriv hotG) 0/2)) :=
  smooth_quadratic_limit hotG_contDiff (by norm_num [hotG, hotN1, hotV,
    Response28.hotBase]) hotG_deriv_zero

private theorem exp4_as_exp2 (s : ℝ) :
    Real.exp (-4*s) = Real.exp (-2*s)^2 := by
  have h2 : Real.exp (-2*s) = Real.exp (-s)^2 := by
    simpa using exp_neg_scaled s 2
  calc
    Real.exp (-4*s) = Real.exp (-s)^4 := exp_neg_scaled s 4
    _ = (Real.exp (-s)^2)^2 := by ring
    _ = Real.exp (-2*s)^2 := by rw [← h2]

private theorem exp6_as_exp2 (s : ℝ) :
    Real.exp (-6*s) = Real.exp (-2*s)^3 := by
  have h2 : Real.exp (-2*s) = Real.exp (-s)^2 := by
    simpa using exp_neg_scaled s 2
  calc
    Real.exp (-6*s) = Real.exp (-s)^6 := exp_neg_scaled s 6
    _ = (Real.exp (-s)^2)^3 := by ring
    _ = Real.exp (-2*s)^3 := by rw [← h2]

private theorem coldC_hasDerivAt_zero : HasDerivAt coldC 6 0 := by
  unfold coldC
  apply HasDerivAt.congr_deriv ((hasDerivAt_const 0 (1:ℝ)).sub
    (exp_linear_deriv_at 6 0))
  norm_num

private theorem coldL_hasDerivAt_zero : HasDerivAt coldL 2 0 := by
  unfold coldL
  apply HasDerivAt.congr_deriv ((hasDerivAt_id 0).add
    ((exp_linear_deriv_at 2 0).sub (exp_linear_deriv_at 5 0) |>.div_const 3))
  norm_num

private theorem coldV_hasDerivAt_zero : HasDerivAt coldV 2 0 := by
  unfold coldV
  apply HasDerivAt.congr_deriv
    ((exp_linear_deriv_at 4 0).sub (exp_linear_deriv_at 6 0))
  norm_num

private theorem coldNdiag_hasDerivAt_zero : HasDerivAt coldNdiag (-(3:ℝ)/2) 0 := by
  have hA : HasDerivAt (fun s : ℝ => 1-Real.exp (-s)) 1 0 := by
    have he1 : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1) 0 := by
      simpa using exp_linear_deriv_at 1 0
    apply HasDerivAt.congr_deriv ((hasDerivAt_const 0 (1:ℝ)).sub he1)
    norm_num
  have hB : HasDerivAt
      (fun s : ℝ => 2*Real.exp (-4*s)-3*Real.exp (-6*s)) 10 0 := by
    convert (((exp_linear_deriv_at 4 0).const_mul 2).sub
      ((exp_linear_deriv_at 6 0).const_mul 3)) using 1
    norm_num
  have htail : HasDerivAt
      (fun s : ℝ => (Real.exp (-5*s)-Real.exp (-4*s))/2) (-(1:ℝ)/2) 0 := by
    convert ((exp_linear_deriv_at 5 0).sub (exp_linear_deriv_at 4 0) |>.div_const 2)
      using 1
    norm_num
  unfold coldNdiag
  apply HasDerivAt.congr_deriv ((hA.mul hB).add htail)
  norm_num

private theorem coldK_hasDerivAt_zero : HasDerivAt coldK (-(1:ℝ)/2) 0 := by
  have hQ : HasDerivAt (fun s : ℝ => Real.exp (-6*s)-Real.exp (-4*s)) (-2) 0 := by
    apply HasDerivAt.congr_deriv ((exp_linear_deriv_at 6 0).sub
      (exp_linear_deriv_at 4 0))
    norm_num
  have hbase0 : Response28.coldBase 0 = (1:ℝ)/2 := by
    norm_num [Response28.coldBase]
  have hprod : HasDerivAt
      (fun s : ℝ => Response28.coldBase s*(Real.exp (-6*s)-Real.exp (-4*s))) (-1) 0 := by
    apply HasDerivAt.congr_deriv (Response28.coldBase_hasDerivAt_zero.mul hQ)
    simp [hbase0]
  unfold coldK
  apply HasDerivAt.congr_deriv (coldNdiag_hasDerivAt_zero.sub hprod)
  norm_num

private theorem ratio_first {f g : ℝ → ℝ} {a b : ℝ}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : HasDerivAt f a 0) (hg : HasDerivAt g b 0) (hb : b ≠ 0)
    (hgpos : ∀ s, 0 < s → 0 < g s) :
    Tendsto (fun s => f s/g s) (𝓝[>] (0:ℝ)) (𝓝 (a/b)) := by
  have h := (Chord.first_limit hf0 hf).div (Chord.first_limit hg0 hg) hb
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hgs := hgpos s hs
  change (f s/s)/(g s/s) = f s/g s
  field_simp [hs.ne', hgs.ne']

theorem coldC_pos {s : ℝ} (hs : 0 < s) : 0 < coldC s := by
  unfold coldC
  have harg : -6*s < 0 := by nlinarith
  have hlt : Real.exp (-6*s) < 1 := Real.exp_lt_one_iff.mpr harg
  linarith

theorem coldV_pos {s : ℝ} (hs : 0 < s) : 0 < coldV s := by
  unfold coldV
  have harg : -6*s < -4*s := by nlinarith
  exact sub_pos.mpr (Real.exp_lt_exp.mpr harg)

theorem coldL_div_C_tendsto :
    Tendsto (fun s => coldL s/coldC s) (𝓝[>] (0:ℝ)) (𝓝 ((2:ℝ)/6)) :=
  ratio_first (by norm_num [coldL]) (by norm_num [coldC])
    coldL_hasDerivAt_zero coldC_hasDerivAt_zero (by norm_num)
    (fun s hs => coldC_pos hs)

theorem coldV_div_C_tendsto :
    Tendsto (fun s => coldV s/coldC s) (𝓝[>] (0:ℝ)) (𝓝 ((2:ℝ)/6)) :=
  ratio_first (by norm_num [coldV]) (by norm_num [coldC])
    coldV_hasDerivAt_zero coldC_hasDerivAt_zero (by norm_num)
    (fun s hs => coldC_pos hs)

theorem coldK_div_C_tendsto :
    Tendsto (fun s => coldK s/coldC s) (𝓝[>] (0:ℝ)) (𝓝 ((-(1:ℝ)/2)/6)) :=
  ratio_first (by norm_num [coldK, coldNdiag, Response28.coldBase])
    (by norm_num [coldC]) coldK_hasDerivAt_zero coldC_hasDerivAt_zero (by norm_num)
    (fun s hs => coldC_pos hs)

theorem alpha_cold_correction_formula {μ : Measure (Space 3)} (hs : Standard μ)
    (k i : Fin 3) (hik : i ≠ k) (s : ℝ)
    (hden : 0 < coldC s-diagonal μ i*coldV s) :
    alpha μ k i s = coldBase s+
      (diffusivity μ k*coldL s+diagonal μ i*coldK s)/
        (coldC s-diagonal μ i*coldV s) := by
  rw [alpha_cold_decomposition hs k i hik s, coldN0_eq_base_mul_C]
  field_simp [hden.ne']
  unfold coldK coldV
  ring_nf

private theorem cold_correction_pointwise {μ : Measure (Space 3)}
    (hsμ : Standard μ) (k i : Fin 3) (hik : i ≠ k) (s : ℝ) (hs : 0 < s)
    (hδ : 0 ≤ diffusivity μ k) (hD : 0 ≤ diagonal μ i)
    (hDupper : diagonal μ i ≤ 2*diffusivity μ k)
    (B K : ℝ) (hBK : 0 ≤ K)
    (hL : |coldL s/coldC s| ≤ B) (hK : |coldK s/coldC s| ≤ K)
    (hV : diagonal μ i*(coldV s/coldC s) < 1/2) :
    |alpha μ k i s-coldBase s| ≤ (2*B+4*K)*diffusivity μ k := by
  have hcpos : 0 < coldC s := coldC_pos hs
  have hnum : diagonal μ i*coldV s < coldC s/2 := by
    calc
      diagonal μ i*coldV s =
          (diagonal μ i*(coldV s/coldC s))*coldC s := by
        field_simp [hcpos.ne']
      _ < (1/2)*coldC s := mul_lt_mul_of_pos_right hV hcpos
      _ = coldC s/2 := by ring
  have hdenlower : coldC s/2 ≤ coldC s-diagonal μ i*coldV s := by linarith
  have hdenpos : 0 < coldC s-diagonal μ i*coldV s := by linarith
  have hnumC :
      |(diffusivity μ k * coldL s+diagonal μ i * coldK s)/coldC s| ≤
        diffusivity μ k*B+diagonal μ i*K := by
    have heq :
        (diffusivity μ k*coldL s+diagonal μ i*coldK s)/coldC s =
          diffusivity μ k*(coldL s/coldC s)+diagonal μ i*(coldK s/coldC s) := by
      field_simp [hcpos.ne']
    rw [heq]
    calc
      |diffusivity μ k * (coldL s/coldC s)+diagonal μ i * (coldK s/coldC s)| ≤
          |diffusivity μ k * (coldL s/coldC s)| + |diagonal μ i * (coldK s/coldC s)| :=
        abs_add_le _ _
      _ ≤ diffusivity μ k*B+diagonal μ i*K := by
        have h1 : |diffusivity μ k * (coldL s/coldC s)| ≤ diffusivity μ k*B := by
          rw [abs_mul, abs_of_nonneg hδ]
          exact mul_le_mul_of_nonneg_left hL hδ
        have h2 : |diagonal μ i * (coldK s/coldC s)| ≤ diagonal μ i*K := by
          rw [abs_mul, abs_of_nonneg hD]
          exact mul_le_mul_of_nonneg_left hK hD
        exact add_le_add h1 h2
  have hquot :
      |(diffusivity μ k*coldL s+diagonal μ i*coldK s)/
        (coldC s-diagonal μ i*coldV s)| ≤
          2*(diffusivity μ k*B+diagonal μ i*K) := by
    calc
      |(diffusivity μ k*coldL s+diagonal μ i*coldK s)/
          (coldC s-diagonal μ i*coldV s)| =
            |diffusivity μ k*coldL s+diagonal μ i*coldK s| /
              (coldC s-diagonal μ i*coldV s) := by rw [abs_div, abs_of_pos hdenpos]
      _ ≤ |diffusivity μ k*coldL s+diagonal μ i*coldK s|/(coldC s/2) :=
        div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hdenlower
      _ = 2*(|diffusivity μ k*coldL s+diagonal μ i*coldK s|/coldC s) := by
        field_simp [hcpos.ne']
      _ = 2 * |(diffusivity μ k*coldL s+diagonal μ i*coldK s)/coldC s| := by
        rw [abs_div, abs_of_pos hcpos]
      _ ≤ 2*(diffusivity μ k*B+diagonal μ i*K) := by
        exact mul_le_mul_of_nonneg_left hnumC (by norm_num)
  rw [alpha_cold_correction_formula hsμ k i hik s hdenpos]
  have hcancel : coldBase s+
      (diffusivity μ k*coldL s+diagonal μ i*coldK s)/
        (coldC s-diagonal μ i*coldV s)-coldBase s =
      (diffusivity μ k*coldL s+diagonal μ i*coldK s)/
        (coldC s-diagonal μ i*coldV s) := by ring
  rw [hcancel]
  calc
      |(diffusivity μ k*coldL s+diagonal μ i*coldK s)/
        (coldC s-diagonal μ i*coldV s)| ≤
      2*(diffusivity μ k*B+diagonal μ i*K) := hquot
    _ ≤ 2*(diffusivity μ k*B+(2*diffusivity μ k)*K) := by
      gcongr
    _ = (2*B+4*K)*diffusivity μ k := by ring

theorem hotC_factor (s : ℝ) :
    hotC s = (1-Real.exp (-2*s))^2*(1+2*Real.exp (-2*s)) := by
  rw [hotC, exp4_as_exp2, exp6_as_exp2]
  ring

theorem hotV_factor (s : ℝ) :
    hotV s = 2*Real.exp (-2*s)^2*(1-Real.exp (-2*s)) := by
  rw [hotV, exp4_as_exp2, exp6_as_exp2]
  ring

theorem hotC_pos {s : ℝ} (hs : 0 < s) : 0 < hotC s := by
  have hu : Real.exp (-2*s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [hotC_factor]
  positivity

theorem hotV_pos {s : ℝ} (hs : 0 < s) : 0 < hotV s := by
  have hu : Real.exp (-2*s) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [hotV_factor]
  positivity

theorem hotG_div_C_tendsto :
    Tendsto (fun s => hotG s/hotC s) (𝓝[>] (0:ℝ))
      (𝓝 ((deriv (deriv hotG) 0/2)/12)) := by
  have hG := hotG_quadratic_limit
  have hC := hotC_quadratic_limit
  have hq : Tendsto (fun s => (hotG s/s^2)/(hotC s/s^2))
      (𝓝[>] (0:ℝ)) (𝓝 ((deriv (deriv hotG) 0/2)/12)) := by
    exact hG.div hC (by norm_num)
  apply hq.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hcs := hotC_pos hs
  field_simp [hs.ne', hcs.ne']

private theorem abs_eventually_bound {α : Type*} {F : Filter α} {f : α → ℝ} {l : ℝ}
    (h : Tendsto f F (𝓝 l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s in F, |f s| ≤ C := by
  refine ⟨|l|+1, by positivity, ?_⟩
  have hb : ∀ᶠ s in F, f s ∈ Metric.ball l 1 :=
    h.eventually (Metric.ball_mem_nhds l (by norm_num))
  filter_upwards [hb] with s hs
  have hs' : |f s-l| < 1 := by simpa [Real.dist_eq] using hs
  calc
    |f s| = |(f s-l)+l| := by congr 1; ring
    _ ≤ |f s-l|+|l| := abs_add_le _ _
    _ ≤ 1+|l| := by linarith
    _ = |l|+1 := by ring

theorem hot_correction_sequence (ρ : ℕ → Measure (Space 3)) (T σ : ℕ → ℝ)
    (k : Fin 3) (hs : ∀ n, Standard (ρ n))
    (hT : Tendsto T atTop (𝓝[>] (0:ℝ)))
    (hσ : ∀ n, σ n ∈ Ioc (0:ℝ) (T n))
    (hδ : Tendsto (fun n => diffusivity (ρ n) k/T n) atTop (𝓝 0)) :
    Tendsto (fun n => (alpha (ρ n) k k (σ n)-hotBase (σ n))/T n)
      atTop (𝓝 0) := by
  have hT0 : Tendsto T atTop (𝓝 (0:ℝ)) := hT.mono_right nhdsWithin_le_nhds
  have hσ0 : Tendsto σ atTop (𝓝 (0:ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT0
      (fun n => le_of_lt (hσ n).1) (fun n => (hσ n).2)
  have hσwithin : Tendsto σ atTop (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hσ0, Filter.Eventually.of_forall fun n => (hσ n).1⟩
  have hR := hotG_div_C_tendsto.comp hσwithin
  obtain ⟨B,hB0,hB⟩ := abs_eventually_bound hR
  have hBseq : ∀ᶠ n in atTop, |hotG (σ n)/hotC (σ n)| ≤ B := hB
  have hupper : Tendsto (fun n => B * |diffusivity (ρ n) k/T n|)
      atTop (𝓝 (0:ℝ)) := by
    simpa using hδ.abs.const_mul B
  have hlower : Tendsto (fun n => -(B * |diffusivity (ρ n) k/T n|))
      atTop (𝓝 (0:ℝ)) := by simpa using hupper.neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [hBseq] with n hn
    let s := σ n
    let δ := diffusivity (ρ n) k
    have hspos : 0 < s := (hσ n).1
    have hδnonneg : 0 ≤ δ := (hs n).diffusivity_nonneg (by norm_num : 2 ≤ 3) k
    have hcpos : 0 < hotC s := hotC_pos hspos
    have hvpos : 0 < hotV s := hotV_pos hspos
    have hden : 0 < hotC s+δ*hotV s := add_pos_of_pos_of_nonneg hcpos
      (mul_nonneg hδnonneg hvpos.le)
    have hden' : 0 < hotC s+diffusivity (ρ n) k*hotV s := by simpa [δ] using hden
    have hdecomp : alpha (ρ n) k k s = hotBase s+δ*hotG s/(hotC s+δ*hotV s) := by
      rw [alpha_hot_decomposition (hs n) k s, hotN0_eq_base_mul_C]
      unfold hotG
      simp only [δ]
      field_simp [hden'.ne']
      ring
    have hratio : |hotG s/(hotC s+δ*hotV s)| ≤ B := by
      have hratio' : |hotG s/(hotC s+δ*hotV s)| ≤ |hotG s/hotC s| := by
        rw [abs_div, abs_div, abs_of_pos hden, abs_of_pos hcpos]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hcpos
          (by nlinarith [mul_nonneg hδnonneg hvpos.le])
      exact hratio'.trans hn
    have hsmall : |(alpha (ρ n) k k s-hotBase s)/T n| ≤ B * |δ/T n| := by
      have htpos : 0 < T n := lt_of_lt_of_le hspos (hσ n).2
      have heq : (alpha (ρ n) k k s-hotBase s)/T n =
          (δ*hotG s/(hotC s+δ*hotV s))/T n := by rw [hdecomp]; ring
      rw [heq]
      have hfactor : (δ*hotG s/(hotC s+δ*hotV s))/T n =
          (δ/T n)*(hotG s/(hotC s+δ*hotV s)) := by
        field_simp [htpos.ne', hden.ne']
      rw [hfactor, abs_mul]
      calc
        |δ / T n| * |hotG s/(hotC s+δ*hotV s)| ≤ |δ / T n| * B :=
          mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
        _ = B * |δ / T n| := by ring
    have hlow := (abs_le.mp hsmall).1
    exact hlow
  · filter_upwards [hBseq] with n hn
    let s := σ n
    let δ := diffusivity (ρ n) k
    have hspos : 0 < s := (hσ n).1
    have hδnonneg : 0 ≤ δ := (hs n).diffusivity_nonneg (by norm_num : 2 ≤ 3) k
    have hcpos : 0 < hotC s := hotC_pos hspos
    have hvpos : 0 < hotV s := hotV_pos hspos
    have hden : 0 < hotC s+δ*hotV s := add_pos_of_pos_of_nonneg hcpos
      (mul_nonneg hδnonneg hvpos.le)
    have hden' : 0 < hotC s+diffusivity (ρ n) k*hotV s := by simpa [δ] using hden
    have hdecomp : alpha (ρ n) k k s = hotBase s+δ*hotG s/(hotC s+δ*hotV s) := by
      rw [alpha_hot_decomposition (hs n) k s, hotN0_eq_base_mul_C]
      unfold hotG
      simp only [δ]
      field_simp [hden'.ne']
      ring
    have hratio : |hotG s/(hotC s+δ*hotV s)| ≤ B := by
      have hratio' : |hotG s/(hotC s+δ*hotV s)| ≤ |hotG s/hotC s| := by
        rw [abs_div, abs_div, abs_of_pos hden, abs_of_pos hcpos]
        exact div_le_div_of_nonneg_left (abs_nonneg _) hcpos
          (by nlinarith [mul_nonneg hδnonneg hvpos.le])
      exact hratio'.trans hn
    have hsmall : |(alpha (ρ n) k k s-hotBase s)/T n| ≤ B * |δ/T n| := by
      have htpos : 0 < T n := lt_of_lt_of_le hspos (hσ n).2
      have heq : (alpha (ρ n) k k s-hotBase s)/T n =
          (δ*hotG s/(hotC s+δ*hotV s))/T n := by rw [hdecomp]; ring
      rw [heq]
      have hfactor : (δ*hotG s/(hotC s+δ*hotV s))/T n =
          (δ/T n)*(hotG s/(hotC s+δ*hotV s)) := by
        field_simp [htpos.ne', hden.ne']
      rw [hfactor, abs_mul]
      calc
        |δ / T n| * |hotG s/(hotC s+δ*hotV s)| ≤ |δ / T n| * B :=
          mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
        _ = B * |δ / T n| := by ring
    exact (abs_le.mp hsmall).2

theorem hot_sequence_asymptotic (ρ : ℕ → Measure (Space 3)) (T σ : ℕ → ℝ)
    (k : Fin 3) (hs : ∀ n, Standard (ρ n))
    (hT : Tendsto T atTop (𝓝[>] (0:ℝ)))
    (hσ : ∀ n, σ n ∈ Ioc (0:ℝ) (T n))
    (hδ : Tendsto (fun n => diffusivity (ρ n) k/T n) atTop (𝓝 0)) :
    Tendsto (fun n => (alpha (ρ n) k k (σ n)-1+(13:ℝ)/6*σ n)/T n)
      atTop (𝓝 0) := by
  have hc := hot_correction_sequence ρ T σ k hs hT hσ hδ
  have hb := hotBase_sequence_remainder σ T hT hσ
  have hsum := hc.add hb
  have hsum' : Tendsto (fun n => (alpha (ρ n) k k (σ n)-hotBase (σ n))/T n+
      (hotBase (σ n)-1+(13:ℝ)/6*σ n)/T n) atTop (𝓝 (0:ℝ)) := by simpa using hsum
  apply hsum'.congr'
  filter_upwards with n
  have hspos : 0 < σ n := (hσ n).1
  have htpos : 0 < T n := lt_of_lt_of_le hspos (hσ n).2
  field_simp [htpos.ne']
  ring

theorem cold_correction_sequence (ρ : ℕ → Measure (Space 3)) (T σ : ℕ → ℝ)
    (k i : Fin 3) (hik : i ≠ k) (hs : ∀ n, Standard (ρ n))
    (hT : Tendsto T atTop (𝓝[>] (0:ℝ)))
    (hσ : ∀ n, σ n ∈ Ioc (0:ℝ) (T n))
    (hδ : Tendsto (fun n => diffusivity (ρ n) k/T n) atTop (𝓝 0)) :
    Tendsto (fun n => (alpha (ρ n) k i (σ n)-coldBase (σ n))/T n)
      atTop (𝓝 0) := by
  have hT0 : Tendsto T atTop (𝓝 (0:ℝ)) := hT.mono_right nhdsWithin_le_nhds
  have hσ0 : Tendsto σ atTop (𝓝 (0:ℝ)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT0
      (fun n => le_of_lt (hσ n).1) (fun n => (hσ n).2)
  have hσwithin : Tendsto σ atTop (𝓝[>] (0:ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨hσ0, Filter.Eventually.of_forall fun n => (hσ n).1⟩
  have hδ0 : Tendsto (fun n => diffusivity (ρ n) k) atTop (𝓝 (0:ℝ)) := by
    have hmul : Tendsto (fun n => diffusivity (ρ n) k/T n*T n)
        atTop (𝓝 (0:ℝ)) := by simpa using hδ.mul hT0
    apply hmul.congr'
    filter_upwards with n
    have htpos : 0 < T n := lt_of_lt_of_le (hσ n).1 (hσ n).2
    field_simp [htpos.ne']
  have hD0 : Tendsto (fun n => diagonal (ρ n) i) atTop (𝓝 (0:ℝ)) := by
    have h2δ : Tendsto (fun n => 2*diffusivity (ρ n) k) atTop (𝓝 (0:ℝ)) := by
      simpa using hδ0.const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      h2δ (fun n => (hs n).diag_nonneg i) ?_
    intro n
    have hbound := Small.cold_diff (by norm_num : 2 ≤ 3) (hs n)
      (rfl : diffusivity (ρ n) k = diffusivity (ρ n) k) hik
    norm_num [order] at hbound ⊢
    exact hbound
  have hLlim := coldL_div_C_tendsto.comp hσwithin
  have hKlim := coldK_div_C_tendsto.comp hσwithin
  have hVlim := coldV_div_C_tendsto.comp hσwithin
  obtain ⟨BL,hBL0,hBL⟩ := abs_eventually_bound hLlim
  obtain ⟨BK,hBK0,hBK⟩ := abs_eventually_bound hKlim
  obtain ⟨BV,hBV0,hBV⟩ := abs_eventually_bound hVlim
  have hLseq : ∀ᶠ n in atTop, |coldL (σ n)/coldC (σ n)| ≤ BL := hBL
  have hKseq : ∀ᶠ n in atTop, |coldK (σ n)/coldC (σ n)| ≤ BK := hBK
  have hVseq : ∀ᶠ n in atTop, |coldV (σ n)/coldC (σ n)| ≤ BV := hBV
  have hprod0 : Tendsto (fun n => diagonal (ρ n) i*(coldV (σ n)/coldC (σ n)))
      atTop (𝓝 (0:ℝ)) := by
    have hprod := bdd_le_mul_tendsto_zero' BV hVseq hD0
    simpa [mul_comm] using hprod
  have hprodHalf : ∀ᶠ n in atTop,
      diagonal (ρ n) i*(coldV (σ n)/coldC (σ n)) < 1/2 :=
    hprod0.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))
  let C₀ := 2*BL+4*BK
  have hC₀ : 0 ≤ C₀ := by positivity
  have hupper : Tendsto (fun n => C₀*|diffusivity (ρ n) k/T n|)
      atTop (𝓝 (0:ℝ)) := by
    simpa [C₀] using hδ.abs.const_mul C₀
  have hlower : Tendsto (fun n => -(C₀*|diffusivity (ρ n) k/T n|))
      atTop (𝓝 (0:ℝ)) := by simpa using hupper.neg
  have hsmall : ∀ᶠ n in atTop,
      |(alpha (ρ n) k i (σ n)-coldBase (σ n))/T n| ≤ C₀*|diffusivity (ρ n) k/T n| := by
    filter_upwards [hLseq,hKseq,hprodHalf] with n hLn hKn hVn
    have hspos : 0 < σ n := (hσ n).1
    have htpos : 0 < T n := lt_of_lt_of_le hspos (hσ n).2
    have hδnonneg : 0 ≤ diffusivity (ρ n) k :=
      (hs n).diffusivity_nonneg (by norm_num : 2 ≤ 3) k
    have hDnonneg : 0 ≤ diagonal (ρ n) i := (hs n).diag_nonneg i
    have hDupper : diagonal (ρ n) i ≤ 2*diffusivity (ρ n) k := by
      have hbound := Small.cold_diff (by norm_num : 2 ≤ 3) (hs n)
        (rfl : diffusivity (ρ n) k = diffusivity (ρ n) k) hik
      norm_num [order] at hbound ⊢
      exact hbound
    have hpoint := cold_correction_pointwise (hs n) k i hik (σ n) hspos hδnonneg
      hDnonneg hDupper BL BK hBK0 hLn hKn hVn
    have hratioAbs : |diffusivity (ρ n) k/T n| = diffusivity (ρ n) k/T n := by
      rw [abs_div, abs_of_nonneg hδnonneg, abs_of_pos htpos]
    calc
      |(alpha (ρ n) k i (σ n)-coldBase (σ n))/T n| =
          |alpha (ρ n) k i (σ n)-coldBase (σ n)|/T n := by rw [abs_div, abs_of_pos htpos]
      _ ≤ (C₀*diffusivity (ρ n) k)/T n := div_le_div_of_nonneg_right hpoint htpos.le
      _ = C₀*|diffusivity (ρ n) k/T n| := by rw [hratioAbs]; field_simp [htpos.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · exact hsmall.mono fun n hn => (abs_le.mp hn).1
  · exact hsmall.mono fun n hn => (abs_le.mp hn).2

theorem cold_sequence_asymptotic (ρ : ℕ → Measure (Space 3)) (T σ : ℕ → ℝ)
    (k i : Fin 3) (hik : i ≠ k) (hs : ∀ n, Standard (ρ n))
    (hT : Tendsto T atTop (𝓝[>] (0:ℝ)))
    (hσ : ∀ n, σ n ∈ Ioc (0:ℝ) (T n))
    (hδ : Tendsto (fun n => diffusivity (ρ n) k/T n) atTop (𝓝 0)) :
    Tendsto (fun n => (alpha (ρ n) k i (σ n)-(1:ℝ)/2+(7:ℝ)/4*σ n)/T n)
      atTop (𝓝 0) := by
  have hc := cold_correction_sequence ρ T σ k i hik hs hT hσ hδ
  have hb := coldBase_sequence_remainder σ T hT hσ
  have hsum := hc.add hb
  have hsum' : Tendsto (fun n => (alpha (ρ n) k i (σ n)-coldBase (σ n))/T n+
      (coldBase (σ n)-(1:ℝ)/2+(7:ℝ)/4*σ n)/T n) atTop (𝓝 (0:ℝ)) := by simpa using hsum
  apply hsum'.congr'
  filter_upwards with n
  have hspos : 0 < σ n := (hσ n).1
  have htpos : 0 < T n := lt_of_lt_of_le hspos (hσ n).2
  field_simp [htpos.ne']
  ring

end Limits
end Response28
end Dual
end
end Landau.Sharp
