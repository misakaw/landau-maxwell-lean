module
public import Sharp.PlaneAxis28
public import Sharp.PlaneBudget28Linear

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace PlaneAxis

def rankJ_A (t x : ℝ) := 1/(4*t)+3*(x-1)+9*(x-1)^2*t+(x-1)/2
def rankJ_B (t x : ℝ) := 1+6*(x-1)*t

def rankJ_raw (t x p r : ℝ) :=
  2*Real.exp (6*t*(x-1))*
    (((1/(2*Real.sqrt t)+3*(x-1)*Real.sqrt t)*Real.sqrt p+
        Real.sqrt t*r)^2+(x-1)*p/2)

theorem rankJ_raw_difference (t x p q rp rq : ℝ) (ht : 0 < t)
    (hp : 0 ≤ p) (hq : 0 ≤ q) :
    rankJ_raw t x p rp-rankJ_raw t x q rq =
      2*Real.exp (6*t*(x-1))*
        (rankJ_A t x*(p-q)+rankJ_B t x*(Real.sqrt p*rp-Real.sqrt q*rq)+
          t*(rp^2-rq^2)) := by
  have hs : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht)
  have hs2 : (Real.sqrt t)^2=t := Real.sq_sqrt ht.le
  have hcoef :
      (1/(2*Real.sqrt t)+3*(x-1)*Real.sqrt t)^2+(x-1)/2 = rankJ_A t x := by
    unfold rankJ_A
    field_simp [hs,ht.ne']
    rw [hs2]
    ring
  have hcross : 2*(1/(2*Real.sqrt t)+3*(x-1)*Real.sqrt t)*Real.sqrt t =
      rankJ_B t x := by
    unfold rankJ_B
    field_simp [hs]
    rw [hs2]
    ring
  have hp2 : (Real.sqrt p)^2=p := Real.sq_sqrt hp
  have hq2 : (Real.sqrt q)^2=q := Real.sq_sqrt hq
  unfold rankJ_raw
  rw [add_sq,add_sq]
  simp only [mul_pow,hs2,hp2,hq2]
  linear_combination (2*Real.exp (6*t*(x-1)))*(p-q)*hcoef +
    (2*Real.exp (6*t*(x-1)))*(Real.sqrt p*rp-Real.sqrt q*rq)*hcross

theorem rank_one_clockAxisJ_difference {μ : Measure (Space 2)} {t x : ℝ}
    (ht : 0 < t) (hx : 0 < x)
    (hh : diffusivity μ 0 = 0) (hc : diffusivity μ 1 = 2) :
    clockAxisJ μ 0 t x-clockAxisJ μ 1 t x =
      2*Real.exp (6*t*(x-1))*
        (Real.exp (-8*t*x)*(-2*rankJ_A t x+8*x*rankJ_B t x) +
          32*t*x^2*Real.exp (-24*t*x)/(1-Real.exp (-16*t*x))) := by
  have hrate : relaxationRate 2 = 8 := by norm_num [relaxationRate,order]
  have hp0 : prescribed μ (t*x) 0 = 1-Real.exp (-8*t*x) := by
    simp [prescribed,thermalFactor,hrate,hh]
    ring
  have hp1 : prescribed μ (t*x) 1 = 1+Real.exp (-8*t*x) := by
    simp [prescribed,thermalFactor,hrate,hc]
    ring
  have hepos : 0 < Real.exp (-8*t*x) := Real.exp_pos _
  have helt : Real.exp (-8*t*x) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hpm : 0 < prescribed μ (t*x) 0 := by rw [hp0]; linarith
  have hpc : 0 < prescribed μ (t*x) 1 := by rw [hp1]; positivity
  have hspm : Real.sqrt (prescribed μ (t*x) 0) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpm)
  have hspc : Real.sqrt (prescribed μ (t*x) 1) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpc)
  have hrdm : clockRootD μ 0 t x =
      4*x*Real.exp (-8*t*x)/Real.sqrt (prescribed μ (t*x) 0) := by
    rw [clockRootD,clockRoot,driftRate,order,hp0]
    norm_num
    field_simp [hspm]
    ring
  have hrdc : clockRootD μ 1 t x =
      -4*x*Real.exp (-8*t*x)/Real.sqrt (prescribed μ (t*x) 1) := by
    rw [clockRootD,clockRoot,driftRate,order,hp1]
    norm_num
    field_simp [hspc]
    ring
  have hprod0 : Real.sqrt (prescribed μ (t*x) 0)*clockRootD μ 0 t x =
      4*x*Real.exp (-8*t*x) := by rw [hrdm]; field_simp [hspm]
  have hprod1 : Real.sqrt (prescribed μ (t*x) 1)*clockRootD μ 1 t x =
      -4*x*Real.exp (-8*t*x) := by rw [hrdc]; field_simp [hspc]
  have hrootdiff : (clockRootD μ 0 t x)^2-(clockRootD μ 1 t x)^2 =
      32*x^2*Real.exp (-24*t*x)/(1-Real.exp (-16*t*x)) := by
    rw [hrdm,hrdc,hp0,hp1]
    have he2 : Real.exp (-(x*8*t))^2=Real.exp (-(x*t*16)) := by
      calc
        Real.exp (-(x*8*t))^2 = Real.exp (-(x*8*t))*Real.exp (-(x*8*t)) := by ring
        _ = Real.exp (-(x*8*t) + -(x*8*t)) := by rw [← Real.exp_add]
        _ = Real.exp (-(x*t*16)) := by congr 1; ring
    have he' : Real.exp (-(x*8*t)) < 1 := by
      simpa only [show -(x*8*t) = -8*t*x by ring] using helt
    have hden : 1-Real.exp (-(x*8*t)) ≠ 0 := by linarith
    have hden2 : 1-Real.exp (-(x*t*16)) ≠ 0 := by
      have hepos' : 0 < Real.exp (-(x*8*t)) := Real.exp_pos _
      have he2lt : Real.exp (-(x*8*t))^2 < 1 := by
        have hpos' : 0 < 1-Real.exp (-(x*8*t)) := by linarith
        nlinarith [mul_pos hepos' hpos']
      rw [he2] at he2lt
      linarith
    field_simp [hden,hden2,Real.exp_ne_zero]
    have he3 : Real.exp (-(x*t*24))=Real.exp (-(x*8*t))^3 := by
      calc
        Real.exp (-(x*t*24)) = Real.exp (-(x*8*t)+-(x*8*t)+-(x*8*t)) := by congr 1; ring
        _ = Real.exp (-(x*8*t))*Real.exp (-(x*8*t))*Real.exp (-(x*8*t)) := by rw [Real.exp_add,Real.exp_add]
        _ = Real.exp (-(x*8*t))^3 := by ring
    have hp0n : 0 ≤ 1-Real.exp (-(x*t*8)) := by
      have : Real.exp (-(x*t*8)) < 1 := by
        simpa only [show -(x*t*8) = -(x*8*t) by ring] using he'
      linarith
    have hp1n : 0 ≤ 1+Real.exp (-(x*t*8)) := by positivity
    have hp0n' : 0 ≤ 1-Real.exp (-(x*8*t)) := by
      rw [show -(x*8*t)=-(x*t*8) by ring]
      exact hp0n
    have hp1n' : 0 ≤ 1+Real.exp (-(x*8*t)) := by
      rw [show -(x*8*t)=-(x*t*8) by ring]
      exact hp1n
    rw [he2,he3]
    rw [Real.sq_sqrt hp0n',Real.sq_sqrt hp1n']
    have hprodroot : (1-Real.exp (-(x*8*t)))*(1+Real.exp (-(x*8*t))) =
        1-Real.exp (-(x*t*16)) := by
      rw [show Real.exp (-(x*t*16)) = Real.exp (-(x*8*t))^2 by exact he2.symm]
      ring
    rw [hprodroot]
    rw [show Real.exp (-(x*t*16)) = Real.exp (-(x*t*8))^2 by
      calc
        Real.exp (-(x*t*16)) = Real.exp (-(x*t*8) + -(x*t*8)) := by congr 1; ring
        _ = Real.exp (-(x*t*8))^2 := by rw [Real.exp_add]; ring]
    ring_nf
  have hg : clockAxisG 2 = 3 := by norm_num [clockAxisG,order]
  unfold clockAxisJ
  rw [hg]
  rw [show 2*3*t*(x-1)=6*t*(x-1) by ring]
  norm_num [order]
  have hrootinv : (Real.sqrt t)⁻¹*(1/2)=1/(2*Real.sqrt t) := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr ht)]
  rw [hrootinv]
  change rankJ_raw t x (prescribed μ (t*x) 0) (clockRootD μ 0 t x) -
      rankJ_raw t x (prescribed μ (t*x) 1) (clockRootD μ 1 t x) = _
  rw [rankJ_raw_difference t x _ _ _ _ ht hpm.le hpc.le,hprod0,hprod1,hrootdiff,hp0,hp1]
  rw [show Real.exp (-8*t*x)=Real.exp (-(8*t*x)) by congr 1; ring]
  rw [show Real.exp (-24*t*x)=Real.exp (-(24*t*x)) by congr 1; ring]
  rw [show Real.exp (-16*t*x)=Real.exp (-(16*t*x)) by congr 1; ring]
  linear_combination

end PlaneAxis
end
end Landau.Sharp
