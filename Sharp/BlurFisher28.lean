module
public import Sharp.BlurTemps28
public import Sharp.ShiftAbsorbed28
public import Sharp.ChordKernel
public import Sharp.PlaneAxis28
public import Sharp.TagThreshold

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {ν : Curve 2} {μ : Measure (Space 2)} {t : ℝ}

namespace Blur.Plane

open Landau.Dynamics Landau.Velocity.Atom

variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {j i : Fin 2} {δ u : ℝ}

theorem chord_hot_general (hj : δ = diffusivity A.start j) :
    chordInfo A.start 0 2 t j =
      (PlaneAxis.s t + (1-δ)*PlaneAxis.M t) /
        ((PlaneAxis.s t-PlaneAxis.B t)*(PlaneAxis.s t+PlaneAxis.B t)) := by
  obtain ⟨h0,h2⟩ := PlaneAxis.bands_two t
  rw [chordInfo,h0,h2,Chord.meanWidth,PlaneAxis.angular_two,Chord.offset,hj]
  have hscale : scale t = 1-PlaneAxis.u t := by simp [scale,PlaneAxis.u]
  rw [hscale]
  unfold PlaneAxis.s PlaneAxis.B PlaneAxis.M
  ring_nf

theorem chord_cold_general (hs : Standard A.start) (hj : δ = diffusivity A.start j)
    (hi : i ≠ j) :
    chordInfo A.start 0 2 t i =
      (PlaneAxis.s t - (1-δ)*PlaneAxis.M t) /
        ((PlaneAxis.s t-PlaneAxis.B t)*(PlaneAxis.s t+PlaneAxis.B t)) := by
  obtain ⟨h0,h2⟩ := PlaneAxis.bands_two t
  have hdi : diffusivity A.start i = 2-δ := by
    have hform (k : Fin 2) : diffusivity A.start k = 2-diagonal A.start k := by
      norm_num [diffusivity,order]
    calc
      diffusivity A.start i = 2-diagonal A.start i := hform i
      _ = 2-diffusivity A.start j := by rw [plane_side hs j i hi, hform j]
      _ = 2-δ := by rw [hj]
  rw [chordInfo,h0,h2,Chord.meanWidth,PlaneAxis.angular_two,Chord.offset,hdi]
  have hscale : scale t = 1-PlaneAxis.u t := by simp [scale,PlaneAxis.u]
  rw [hscale]
  unfold PlaneAxis.s PlaneAxis.B PlaneAxis.M
  ring_nf

theorem small_parameters (q δ : ℝ) (hq : 0 < q) (hq' : q ≤ 1/1000)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ q/10000) :
    let u := 1-q
    let L := u*(1+u+u^2)/3
    let K := (6-4*q+q^2)/3
    999/1000 ≤ u ∧ u < 1 ∧ 998/1000 ≤ L ∧ L ≤ 1 ∧
      19986/10000 ≤ K ∧ K ≤ 2 ∧ 0 ≤ δ/q ∧ δ/q ≤ 1/10000 := by
  dsimp
  have hu0 : 999/1000 ≤ 1-q := by linarith
  have hu1 : 1-q < 1 := by linarith
  have hu2 : (998:ℝ)/1000 ≤ (1-q)^2 := by
    nlinarith [sq_nonneg ((1-q)-(999:ℝ)/1000)]
  have hu3 : (997:ℝ)/1000 ≤ (1-q)^3 := by
    have hmul := mul_le_mul_of_nonneg_left hu2 (show 0 ≤ 1-q by linarith)
    have hmul' := mul_le_mul_of_nonneg_right hu0 (by norm_num : 0 ≤ (998:ℝ)/1000)
    nlinarith [hmul, hmul']
  have hu2' : (1-q)^2 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(1-q)) (by positivity : 0 ≤ 1+(1-q))]
  have hu3' : (1-q)^3 ≤ 1 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(1-q))
      (by positivity : 0 ≤ 1+(1-q)+(1-q)^2)]
  have hLlow : (998:ℝ)/1000 ≤ (1-q)*(1+(1-q)+(1-q)^2)/3 := by
    nlinarith [hu0,hu2,hu3]
  have hLup : (1-q)*(1+(1-q)+(1-q)^2)/3 ≤ 1 := by
    nlinarith [hu0,hu1,hu2',hu3']
  have hKlow : (19986:ℝ)/10000 ≤ (6-4*q+q^2)/3 := by
    nlinarith [sq_nonneg q]
  have hKup : (6-4*q+q^2)/3 ≤ 2 := by
    nlinarith [sq_nonneg q, mul_nonneg hq.le (by linarith : 0 ≤ (1:ℝ)/1000-q)]
  have hαlow : 0 ≤ δ/q := div_nonneg hδ hq.le
  have hαup : δ/q ≤ (1:ℝ)/10000 := by
    field_simp [hq.ne']
    nlinarith [hδ']
  exact ⟨hu0,hu1,hLlow,hLup,hKlow,hKup,hαlow,hαup⟩

theorem hot_small_defect (q δ : ℝ) (hq : 0 < q) (hq' : q ≤ 1/1000)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ q/10000) :
    (q+(1-δ)*((1-q)^3-(1-q)^4)) /
        ((q-( (1-q)-(1-q)^4)/3)*(q+((1-q)-(1-q)^4)/3)) -
      1/((1-δ)*(1-(1-q)^2)^2+δ*(1-(1-q)^2)) ≤ (26/100)/q^2 := by
  let u := 1-q
  let L := u*(1+u+u^2)/3
  let K := (6-4*q+q^2)/3
  let α := δ/q
  let B := (u-u^4)/3
  let M := u^3-u^4
  let D0 := (q-B)*(q+B)
  let T := (1-δ)*(1-u^2)^2+δ*(1-u^2)
  have hp := small_parameters q δ hq hq' hδ hδ'
  dsimp [u,L,K] at hp
  rcases hp with ⟨hu0,hu1,hL0,hL1,hK0,hK1,hα0,hα1⟩
  have hKlow : (19986:ℝ)/10000 ≤ K := by simpa [K] using hK0
  have hLlow : (998:ℝ)/1000 ≤ L := by simpa [L,u] using hL0
  have hqne : q ≠ 0 := hq.ne'
  have hα : δ = q*α := by
    dsimp [α]
    field_simp
  have hB : B = q*L := by
    dsimp [B,L,u]
    ring
  have hKrel : 1-L = q*K := by
    dsimp [L,K,u]
    ring
  have hD0 : D0 = q^3*K*(1+L) := by
    dsimp [D0]
    rw [hB]
    rw [show q-q*L = q*(1-L) by ring, hKrel]
    ring
  have hDpos : 0 < D0 := by
    rw [hD0]
    have hKpos : 0 < K := by linarith [hKlow]
    have hLpos : 0 < 1+L := by linarith [hLlow]
    positivity
  have hu2 : 0 < 1-u^2 := by
    nlinarith [hu0,hu1]
  have hδsmall : δ < 1 := by nlinarith [hδ',hq']
  have h1δ : 0 ≤ 1-δ := by linarith
  have hTpos : 0 < T := by
    dsimp [T]
    positivity
  have hTform : T = q^2*(1+u)*((1+u)*(1-δ)+α) := by
    dsimp [T,α]
    rw [show 1-u^2 = q*(1+u) by dsimp [u]; ring]
    field_simp [hqne]
  have hN : q+(1-δ)*M = q*(1+(1-δ)*u^3) := by
    dsimp [M]
    ring
  have hscaled : q^2*((q+(1-δ)*M)/D0-1/T) =
      (1+(1-δ)*u^3)/(K*(1+L)) - 1/((1+u)*((1+u)*(1-δ)+α)) := by
    rw [hN,hD0,hTform]
    field_simp [hqne, hDpos.ne', hTpos.ne']
  have hden1 : 0 < K*(1+L) := mul_pos (by linarith [hKlow]) (by linarith [hLlow])
  have hden2 : 0 < (1+u)*((1+u)*(1-δ)+α) := by
    positivity
  have hnum1 : 1+(1-δ)*u^3 ≤ 2 := by
    have hu3 : 0 ≤ u^3 ∧ u^3 ≤ 1 := by
      constructor <;> nlinarith [hu0,hu1]
    have hδ1 : 0 ≤ 1-δ := by nlinarith [hδ',hq']
    nlinarith [hu3.1, hu3.2, hδ1]
  have hLplus : (1998:ℝ)/1000 ≤ 1+L := by linarith [hLlow]
  have hprod1 : (3993:ℝ)/1000 ≤ K*(1+L) := by
    have hp1 := mul_le_mul_of_nonneg_right hKlow (by linarith : (0:ℝ) ≤ 1+L)
    have hp2 := mul_le_mul_of_nonneg_left hLplus (by linarith : (0:ℝ) ≤ K)
    nlinarith [hp1,hp2]
  have hhupper : (1+(1-δ)*u^3)/(K*(1+L)) ≤ (501:ℝ)/1000 := by
    apply (div_le_iff₀ hden1).2
    nlinarith [hnum1,hprod1]
  have hdhupper : (1+u)*((1+u)*(1-δ)+α) ≤ (40002:ℝ)/10000 := by
    have hδ1 : 0 ≤ 1-δ := by nlinarith [hδ',hq']
    have hfac : (1+u)*(1-δ) ≤ 2 := by
      have h1u : 0 ≤ 1+u ∧ 1+u ≤ 2 := by constructor <;> linarith
      nlinarith [mul_le_mul_of_nonneg_left (show 0 ≤ 1-δ by linarith) (show 0 ≤ 1+u by linarith)]
    have hbase : 0 ≤ (1+u)*(1-δ)+α := by positivity
    have hbaseup : (1+u)*(1-δ)+α ≤ (20001:ℝ)/10000 := by nlinarith [hfac,hα1]
    nlinarith [mul_le_mul_of_nonneg_left hbaseup (by linarith : 0 ≤ 1+u)]
  have hhlower : (249:ℝ)/1000 ≤ 1/((1+u)*((1+u)*(1-δ)+α)) := by
    apply (le_div_iff₀ hden2).2
    nlinarith [hdhupper]
  have hfinal : q^2*((q+(1-δ)*M)/D0-1/T) ≤ (26:ℝ)/100 := by
    rw [hscaled]
    nlinarith [hhupper,hhlower]
  apply (le_div_iff₀ (sq_pos_of_pos hq)).2
  simpa [u,B,M,T,D0, mul_comm] using hfinal

theorem cold_small_defect (q δ : ℝ) (hq : 0 < q) (hq' : q ≤ 1/1000)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ q/10000) :
    (q-(1-δ)*((1-q)^3-(1-q)^4)) /
        ((q-( (1-q)-(1-q)^4)/3)*(q+((1-q)-(1-q)^4)/3)) -
      1/((1-δ)*(1-(1-q)^4)+δ*(1-(1-q)^2)) ≤ (52/100)/q := by
  let u := 1-q
  let L := u*(1+u+u^2)/3
  let K := (6-4*q+q^2)/3
  let α := δ/q
  let B := (u-u^4)/3
  let M := u^3-u^4
  let D0 := (q-B)*(q+B)
  let T := (1-δ)*(1-u^4)+δ*(1-u^2)
  have hp := small_parameters q δ hq hq' hδ hδ'
  dsimp [u,L,K] at hp
  rcases hp with ⟨hu0,hu1,hL0,hL1,hK0,hK1,hα0,hα1⟩
  have hKlow : (19986:ℝ)/10000 ≤ K := by simpa [K] using hK0
  have hLlow : (998:ℝ)/1000 ≤ L := by simpa [L,u] using hL0
  have hqne : q ≠ 0 := hq.ne'
  have hα : δ = q*α := by
    dsimp [α]
    field_simp
  have hB : B = q*L := by
    dsimp [B,L,u]
    ring
  have hKrel : 1-L = q*K := by
    dsimp [L,K,u]
    ring
  have hD0 : D0 = q^3*K*(1+L) := by
    dsimp [D0]
    rw [hB]
    rw [show q-q*L = q*(1-L) by ring, hKrel]
    ring
  have hDpos : 0 < D0 := by
    rw [hD0]
    have hKpos : 0 < K := by linarith [hKlow]
    have hLpos : 0 < 1+L := by linarith [hLlow]
    positivity
  have hu2 : 0 < 1-u^2 := by nlinarith [hu0,hu1]
  have hu4 : 0 < 1-u^4 := by
    rw [show 1-u^4 = (1-u^2)*(1+u^2) by ring]
    positivity
  have hδsmall : δ < 1 := by nlinarith [hδ',hq']
  have h1δ : 0 ≤ 1-δ := by linarith
  have hTpos : 0 < T := by
    dsimp [T]
    positivity
  have hTform : T = q*((1-δ)*(1+u+u^2+u^3)+δ*(1+u)) := by
    dsimp [T,u]
    ring_nf
  have hN : q-(1-δ)*M = q^2*(1+u+u^2+α*u^3) := by
    dsimp [M]
    rw [hα]
    dsimp [u]
    ring_nf
  have hscaled : q*( (q-(1-δ)*M)/D0 - 1/T) =
      (1+u+u^2+α*u^3)/(K*(1+L)) -
        1/((1-δ)*(1+u+u^2+u^3)+δ*(1+u)) := by
    rw [hN,hD0,hTform]
    rw [hα]
    dsimp [u]
    field_simp [hqne, hDpos.ne', hTpos.ne']
  have hden1 : 0 < K*(1+L) := mul_pos (by linarith [hKlow]) (by linarith [hLlow])
  have hden2 : 0 < (1-δ)*(1+u+u^2+u^3)+δ*(1+u) := by
    have hu3 : 0 ≤ u^3 := by positivity
    positivity
  have hnum1 : 1+u+u^2+α*u^3 ≤ (30001:ℝ)/10000 := by
    have hu2up : u^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-u) (by positivity : 0 ≤ 1+u)]
    have hu3up : u^3 ≤ 1 := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-u) (by positivity : 0 ≤ 1+u+u^2)]
    nlinarith [hα1,hu0,hu1,hu2up,hu3up]
  have hprod1 : (3993:ℝ)/1000 ≤ K*(1+L) := by
    have hLplus : (1998:ℝ)/1000 ≤ 1+L := by linarith [hLlow]
    have hp1 := mul_le_mul_of_nonneg_right hKlow (by linarith : (0:ℝ) ≤ 1+L)
    have hp2 := mul_le_mul_of_nonneg_left hLplus (by linarith : (0:ℝ) ≤ K)
    nlinarith [hp1,hp2]
  have hcupper : (1+u+u^2+α*u^3)/(K*(1+L)) ≤ (752:ℝ)/1000 := by
    apply (div_le_iff₀ hden1).2
    nlinarith [hnum1,hprod1]
  have hdenupper : (1-δ)*(1+u+u^2+u^3)+δ*(1+u) ≤ 4 := by
    have hsum : 0 ≤ 1+u+u^2+u^3 ∧ 1+u+u^2+u^3 ≤ 4 := by
      constructor <;> nlinarith [hu0,hu1,
        mul_nonneg (by linarith : 0 ≤ 1-u) (by positivity : 0 ≤ 1+u),
        mul_nonneg (by linarith : 0 ≤ 1-u) (by positivity : 0 ≤ 1+u+u^2)]
    have hside : 0 ≤ 1+u ∧ 1+u ≤ 2 := by constructor <;> linarith
    nlinarith [hsum.1,hsum.2,hside.1,hside.2,hδ,h1δ]
  have hclower : (249:ℝ)/1000 ≤ 1/((1-δ)*(1+u+u^2+u^3)+δ*(1+u)) := by
    apply (le_div_iff₀ hden2).2
    nlinarith [hdenupper]
  have hfinal : q*((q-(1-δ)*M)/D0-1/T) ≤ (52:ℝ)/100 := by
    rw [hscaled]
    nlinarith [hcupper,hclower]
  apply (le_div_iff₀ hq).2
  simpa [u,B,M,T,D0,mul_comm] using hfinal

end Blur.Plane
end
end Landau.Sharp
