module
public import Sharp.FastLate28D3Actual
public import Sharp.CostCriterion

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval BigOperators
open Landau.Dynamics Landau.Velocity.Atom
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FastLateD3Min

def sVal (v : ℝ) := 1-v^2
def bVal (v : ℝ) := (v^2-v^6)/2
def mVal (v : ℝ) := 2*v^5*(1-v)
def aVal (v : ℝ) := sVal v-(4/5)*bVal v
def uVal (v : ℝ) := sVal v+bVal v/2
def numVal (v : ℝ) := sVal v-(3/10)*bVal v+(4/5)*mVal v
def denVal (v : ℝ) := aVal v*uVal v
def upperVal (v : ℝ) := numVal v/denVal v
def gapPoly (v : ℝ) :=
  160*denVal v*(6-v^6)-477*v^2*(sVal v)^2*numVal v*(6-v^6)+
    2052*v^2*(sVal v)^2*denVal v

def bern24 : List ℝ :=
  [960,
   76643/100,
   1031139751/1725000,
   573391270119/1265000000,
   8817060049591/26565000000,
   7715722800328181/33206250000000,
   6442596051151793579/42061250000000000,
   83634404124901456873/901312500000000000,
   5701659685780212641879/114917343750000000000,
   8791730914547529046149/399018554687500000000,
   2025699416800954790792063/239411132812500000000000,
   224297466701288975104246769/30470507812500000000000000,
   4382718817841190960033946757/253920898437500000000000000,
   24564692187289636464784548003/668212890625000000000000000,
   1545495962916638643755758401372529/23941113281250000000000000000000,
   39668261227472048208358645526169447/399018554687500000000000000000000,
   3147041991291006816925199125618730903/22444793701171875000000000000000000,
   245452362996726331686622361429817253/1320281982421875000000000000000000,
   34555518587469799011638599174818953/146697998046875000000000000000000,
   7790582629644762600404405897155291/27023315429687500000000000000000,
   11133808900910441170600500607328441/32427978515625000000000000000000,
   3088414219441432247852738982832071/7720947265625000000000000000000,
   160618688521840430291138133507191/350952148437500000000000000000,
   31480261622433313774117070385927/61035156250000000000000000000,
   17512271236863257812777920783303/30517578125000000000000000000]

def bernAux : List ℝ → ℕ → ℕ → ℝ → ℝ
  | [], _, _, _ => 0
  | c::cs, n, i, y =>
      c * (Nat.choose n i : ℝ) * y^i * (1-y)^(n-i) + bernAux cs n (i+1) y

def bernEval (y : ℝ) := bernAux bern24 24 0 y

theorem bern_identity (y : ℝ) :
    gapPoly (1-(13/50)*y) = ((13/50)*y)^2*bernEval y := by
  norm_num [gapPoly,sVal,bVal,mVal,aVal,uVal,numVal,denVal,
    bernEval,bernAux,bern24,Nat.choose]
  ring

theorem bernAux_nonneg (cs : List ℝ) (n i : ℕ) (y : ℝ)
    (hc : ∀ c ∈ cs, 0 ≤ c) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ bernAux cs n i y := by
  induction cs generalizing i with
  | nil => simp [bernAux]
  | cons c cs ih =>
    have hhead : 0 ≤ c := hc c (by simp)
    have htail : ∀ z ∈ cs, 0 ≤ z := by
      intro z hz
      exact hc z (List.mem_cons_of_mem c hz)
    simp only [bernAux]
    apply add_nonneg
    · have hy' : 0 ≤ 1-y := by linarith
      positivity
    · exact ih (i+1) htail

theorem bern_positive {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 < bernEval y := by
  have hcoeff : ∀ c ∈ bern24, 0 ≤ c := by norm_num [bern24]
  by_cases hyone : y = 1
  · subst y
    norm_num [bernEval,bernAux,bern24,Nat.choose]
  have hylt : y < 1 := lt_of_le_of_ne hy1 hyone
  have hpos : 0 < 1-y := by linarith
  have htail : 0 ≤ bernAux bern24.tail 24 1 y := by
    apply bernAux_nonneg
    · intro c hc
      exact hcoeff c (List.mem_of_mem_tail hc)
    · exact hy0
    · exact hy1
  change 0 < bernAux bern24 24 0 y
  rw [bern24,bernAux]
  norm_num [Nat.choose]
  have hhead : 0 < (960:ℝ)*(1-y)^24 :=
    mul_pos (by norm_num) (pow_pos hpos _)
  exact add_pos_of_pos_of_nonneg (by simpa using hhead) htail

theorem gap_pos {v : ℝ} (hv0 : 37/50 ≤ v) (hv1 : v < 1) : 0 < gapPoly v := by
  let y := (50/13)*(1-v)
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by
    dsimp [y]
    nlinarith
  have hv : v = 1-(13/50)*y := by
    dsimp [y]
    ring
  rw [hv,bern_identity]
  have hp : 0 < (13/50)*y := by positivity
  exact mul_pos (sq_pos_of_pos hp) (bern_positive hy0 hy1)

theorem basic_geometry {v : ℝ} (hv0 : 37/50 ≤ v) (hv1 : v < 1) :
    0 < sVal v ∧ sVal v ≤ 1 ∧ 0 ≤ bVal v ∧ bVal v ≤ sVal v ∧
      0 < aVal v ∧ 0 < uVal v ∧ 0 < denVal v ∧
      0 < 1-v^6 ∧ 1-v^6 ≤ 1 := by
  have hv0' : 0 ≤ v := by linarith
  have hv1' : v ≤ 1 := hv1.le
  have hv2 : v^2 ≤ 1 := by nlinarith
  have hv6 : v^6 ≤ v^2 := by
    have hp : v^4 ≤ 1 := by nlinarith [sq_nonneg (v^2)]
    nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hp)]
  have hs : 0 < sVal v := by unfold sVal; nlinarith
  have hb0 : 0 ≤ bVal v := by unfold bVal; nlinarith [hv6]
  have hratio : (1/2)*v^2*(1+v^2) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hv2 (by positivity : 0 ≤ 1+v^2)
    nlinarith [h]
  have hbS : bVal v ≤ sVal v := by
    unfold bVal sVal
    have he : 1-v^2-(v^2-v^6)/2 =
        (1-v^2)*(1-v^2*(1+v^2)/2) := by ring
    have hprod : 0 ≤ (1-v^2)*(1-v^2*(1+v^2)/2) :=
      mul_nonneg (by linarith [hv2]) (by linarith [hratio])
    rw [← sub_nonneg]
    rw [he]
    exact hprod
  have ha : 0 < aVal v := by
    unfold aVal
    nlinarith [hbS,hs]
  have hu : 0 < uVal v := by
    unfold uVal
    nlinarith [hb0,hs]
  have hv2lt : v^2 < 1 := by
    have hpos : 0 < v := by linarith
    have hmul := mul_lt_mul_of_pos_right hv1 hpos
    nlinarith [hmul]
  have hv6lt : v^6 ≤ v^4 := by
    calc
      v^6 = v^4*v^2 := by ring
      _ ≤ v^4*1 := mul_le_mul_of_nonneg_left hv2 (pow_nonneg hv0' 4)
      _ = v^4 := by ring
  have hA : 0 < 1-v^6 := by nlinarith [hv6lt,hv2lt]
  exact ⟨hs,by unfold sVal; nlinarith [pow_nonneg hv0' 2],hb0,hbS,ha,hu,
    mul_pos ha hu,hA,by nlinarith⟩

theorem lower_order {v : ℝ} (hv0 : 37/50 ≤ v) (hv1 : v < 1) :
    1/(1-v^6) ≤ upperVal v ∧ 6/(5+(1-v^6)) ≤ 1/(1-v^6) := by
  obtain ⟨hs,_,hb0,hbS,ha,hu,hd,hA,hA1⟩ := basic_geometry hv0 hv1
  have hM : 0 ≤ mVal v := by
    unfold mVal
    exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (show 0 ≤ v by linarith) _))
      (sub_nonneg.mpr hv1.le)
  have hlin : sVal v*numVal v-denVal v =
      (2/5)*(bVal v)^2+(4/5)*sVal v*mVal v := by
    unfold numVal denVal aVal uVal
    ring
  have hL : 1/sVal v ≤ upperVal v := by
    unfold upperVal
    rw [div_le_div_iff₀ hs hd]
    nlinarith [hlin,hM,sq_nonneg (bVal v)]
  have hAupper : 1-v^6 ≤ 1 := hA1
  have hJ : 6/(5+(1-v^6)) ≤ 1/(1-v^6) := by
    have hden : 0 < 5+(1-v^6) := by linarith
    rw [div_le_div_iff₀ hden hA]
    nlinarith [hAupper]
  have hSA : sVal v ≤ 1-v^6 := by
    unfold sVal
    unfold bVal at hb0
    nlinarith [hb0]
  have hAS : 1/(1-v^6) ≤ 1/sVal v :=
    one_div_le_one_div_of_le hs hSA
  exact ⟨hAS.trans hL,hJ⟩

theorem scalar_bound {v : ℝ} (hv0 : 37/50 ≤ v) (hv1 : v < 1) :
    (3/4)*v^2*(sVal v)^2*((53/10)*upperVal v-(19/5)*(6/(5+(1-v^6)))) < 4/3 := by
  obtain ⟨_,_,_,_,_,_,hden,_,_⟩ := basic_geometry hv0 hv1
  have hq : 0 < 6-v^6 := by
    have hp := (basic_geometry hv0 hv1).2.2.2.2.2.2.2.1
    linarith
  have hg := gap_pos hv0 hv1
  have heq : 4/3-(3/4)*v^2*(sVal v)^2*
      ((53/10)*upperVal v-(19/5)*(6/(5+(1-v^6)))) =
      gapPoly v/(120*denVal v*(6-v^6)) := by
    unfold gapPoly upperVal
    field_simp [ne_of_gt hden,ne_of_gt hq]
    ring
  have hgap : 0 <
      4/3-(3/4)*v^2*(sVal v)^2*
        ((53/10)*upperVal v-(19/5)*(6/(5+(1-v^6)))) := by
    rw [heq]
    exact div_pos hg (by positivity)
  linarith

theorem positive_coeff_sum_bound {T : Fin 3 → ℝ}
    (hT0 : ∀ i, 0 ≤ T i) (hTsum : ∑ i, T i = 3)
    (hTmax : ∀ i, T i ≤ 13/5) :
    ∑ i, max (3*T i-5/2) 0 ≤ 53/10 := by
  have hsumT : T ⟨0,by omega⟩+(T ⟨1,by omega⟩+T ⟨2,by omega⟩)=3 := by
    simpa [Fin.sum_univ_succ] using hTsum
  have hsumC : (3*T ⟨0,by omega⟩-5/2)+(3*T ⟨1,by omega⟩-5/2)+
      (3*T ⟨2,by omega⟩-5/2)=3/2 := by nlinarith [hsumT]
  have hmaxC (i : Fin 3) : 3*T i-5/2 ≤ 53/10 := by nlinarith [hTmax i]
  have hminC (i : Fin 3) : -(5/2) ≤ 3*T i-5/2 := by nlinarith [hT0 i]
  have hsumMax : (∑ i, max (3*T i-5/2) 0) =
      max (3*T ⟨0,by omega⟩-5/2) 0+
      max (3*T ⟨1,by omega⟩-5/2) 0+
      max (3*T ⟨2,by omega⟩-5/2) 0 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [hsumMax]
  by_cases h0 : 0 ≤ 3*T ⟨0,by omega⟩-5/2 <;>
  by_cases h1 : 0 ≤ 3*T ⟨1,by omega⟩-5/2 <;>
  by_cases h2 : 0 ≤ 3*T ⟨2,by omega⟩-5/2
  · have hm0 := max_eq_left h0
    have hm1 := max_eq_left h1
    have hm2 := max_eq_left h2
    rw [hm0,hm1,hm2]
    linarith [hsumC]
  · have hn2 := le_of_lt (lt_of_not_ge h2)
    rw [max_eq_left h0,max_eq_left h1,max_eq_right hn2]
    linarith [hsumC,hminC ⟨2,by omega⟩]
  · have hn1 := le_of_lt (lt_of_not_ge h1)
    rw [max_eq_left h0,max_eq_right hn1,max_eq_left h2]
    linarith [hsumC,hminC ⟨1,by omega⟩]
  · have hn1 := le_of_lt (lt_of_not_ge h1)
    have hn2 := le_of_lt (lt_of_not_ge h2)
    rw [max_eq_left h0,max_eq_right hn1,max_eq_right hn2]
    linarith [hmaxC ⟨0,by omega⟩]
  · have hn0 := le_of_lt (lt_of_not_ge h0)
    rw [max_eq_right hn0,max_eq_left h1,max_eq_left h2]
    linarith [hsumC,hminC ⟨0,by omega⟩]
  · have hn0 := le_of_lt (lt_of_not_ge h0)
    have hn2 := le_of_lt (lt_of_not_ge h2)
    rw [max_eq_right hn0,max_eq_left h1,max_eq_right hn2]
    linarith [hmaxC ⟨1,by omega⟩]
  · have hn0 := le_of_lt (lt_of_not_ge h0)
    have hn1 := le_of_lt (lt_of_not_ge h1)
    rw [max_eq_right hn0,max_eq_right hn1,max_eq_left h2]
    linarith [hmaxC ⟨2,by omega⟩]
  · have hn0 := le_of_lt (lt_of_not_ge h0)
    have hn1 := le_of_lt (lt_of_not_ge h1)
    have hn2 := le_of_lt (lt_of_not_ge h2)
    rw [max_eq_right hn0,max_eq_right hn1,max_eq_right hn2]
    linarith [hsumC]

theorem d3_source_bound {v : ℝ} (hv0 : 37/50 ≤ v) (hv1 : v < 1)
    (T I : Fin 3 → ℝ) (hT0 : ∀ i, 0 ≤ T i) (hTsum : ∑ i, T i = 3)
    (hTmax : ∀ i, T i ≤ 13/5) (hI0 : ∀ i, 0 ≤ I i)
    (hIlower : ∀ i, 1/(1-v^6+v^6*T i) ≤ I i)
    (hIupper : ∀ i, I i ≤ upperVal v) :
    (3/4)*v^2*(sVal v)^2*(∑ i, (3*T i-5/2)*I i) < 4/3 := by
  have hLJ := lower_order hv0 hv1
  have hL0 : 0 ≤ upperVal v := by
    have h := hIupper ⟨0,by omega⟩
    linarith [hI0 ⟨0,by omega⟩]
  let J := 6/(5+(1-v^6))
  let L := upperVal v
  have hterm (i : Fin 3) : (3*T i-5/2)*I i ≤
      max (3*T i-5/2) 0*L + ((3*T i-5/2)-max (3*T i-5/2) 0)*J := by
    by_cases hi : 0 ≤ 3*T i-5/2
    · simp [hi]
      exact mul_le_mul_of_nonneg_left (hIupper i) hi
    · have hic : 3*T i-5/2 < 0 := lt_of_not_ge hi
      have hTlow : T i < 5/6 := by nlinarith [hic]
      have hA := (basic_geometry hv0 hv1).2.2.2.2.2.2.2.1
      have hv6 : 0 ≤ v^6 := by positivity
      have hden : 0 < 1-v^6+v^6*T i :=
        add_pos_of_pos_of_nonneg hA (mul_nonneg hv6 (hT0 i))
      have hJ : J ≤ 1/(1-v^6+v^6*T i) := by
        have hdenle' : 1-v^6+v^6*T i ≤ (5+(1-v^6))/6 := by
          have hcold : 0 ≤ (5/6:ℝ)-T i := by linarith [hTlow]
          have hp := mul_nonneg hv6 hcold
          nlinarith [hp]
        calc
          J = 1/((5+(1-v^6))/6) := by dsimp [J]; field_simp
          _ ≤ 1/(1-v^6+v^6*T i) := one_div_le_one_div_of_le hden hdenle'
      simp [le_of_lt hic]
      exact (mul_le_mul_of_nonpos_left (hIlower i) (le_of_lt hic)).trans
        (mul_le_mul_of_nonpos_left hJ (le_of_lt hic))
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
  have hsumc : ∑ i, (3*T i-5/2) = 3/2 := by
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,hTsum]
    simp
    ring
  have hP := positive_coeff_sum_bound hT0 hTsum hTmax
  have hsum' : (∑ i, (3*T i-5/2)*I i) ≤
      (53/10)*L-(19/5)*J := by
    have hPdef : ∑ i, max (3*T i-5/2) 0 =
        ∑ i, (3*T i-5/2) +
          ∑ i, (max (3*T i-5/2) 0-(3*T i-5/2)) := by
      rw [← Finset.sum_add_distrib]
      congr 1
      ext i
      ring
    have hPge : 3/2 ≤ ∑ i, max (3*T i-5/2) 0 := by
      rw [hPdef,hsumc]
      have hdiffsum : 0 ≤ ∑ i : Fin 3,
          (max (3*T i-5/2) 0-(3*T i-5/2)) := by
        apply Finset.sum_nonneg
        intro i hi
        exact sub_nonneg.mpr (le_max_left _ _)
      linarith
    have hlin : (upperVal v-J)*(∑ i, max (3*T i-5/2) 0)+3/2*J ≤
        (53/10)*L-(19/5)*J := by
      have hmul := mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hLJ.1)
      dsimp [L,J]
      nlinarith [hmul]
    calc
      (∑ i, (3*T i-5/2)*I i) ≤
          (∑ i, max (3*T i-5/2) 0)*L+
            (∑ i, ((3*T i-5/2)-max (3*T i-5/2) 0))*J := by
        calc
          _ ≤ ∑ i, (max (3*T i-5/2) 0*L+
              ((3*T i-5/2)-max (3*T i-5/2) 0)*J) := hsum
          _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul]
      _ = (upperVal v-J)*(∑ i, max (3*T i-5/2) 0)+3/2*J := by
        rw [Finset.sum_sub_distrib,hsumc]
        ring
      _ ≤ (53/10)*L-(19/5)*J := hlin
  have hfactor : 0 ≤ (3/4)*v^2*(sVal v)^2 := by positivity
  calc
    (3/4)*v^2*(sVal v)^2*(∑ i, (3*T i-5/2)*I i) ≤
        (3/4)*v^2*(sVal v)^2*((53/10)*upperVal v-(19/5)*J) :=
      mul_le_mul_of_nonneg_left hsum' hfactor
    _ < 4/3 := by simpa [J] using scalar_bound hv0 hv1

private theorem actual_chord_upper {μ : Measure (Space 3)} {i : Fin 3}
    {t v u s R B M T : ℝ} (ht : 0 < t) (hv : v = Real.exp (-t))
    (hU : u = Real.exp (-2*t)) (hS : s = 1-u)
    (hR : R = thermalFactor 3 t) (hB : B = (u-R)/2)
    (hM : M = 2*v^5*(1-v)) (hT : diagonal μ i = T)
    (hTle : T ≤ 13/5) :
    chordInfo μ (1/5) ((3:ℝ)/order 3) t i ≤ upperVal v := by
  have huv : u = v^2 := by
    calc
      u = Real.exp (-2*t) := hU
      _ = Real.exp (-t)^2 := by
        rw [show -2*t=(-t)+(-t) by ring,Real.exp_add]
        ring
      _ = v^2 := by rw [←hv]
  have hRv : R=v^6 := by
    have hrate : relaxationRate 3=6 := by norm_num [relaxationRate,order]
    calc
      R=thermalFactor 3 t := hR
      _=Real.exp (-6*t) := by rw [thermalFactor,hrate]
      _=Real.exp (-t)^6 := by
        rw [show -6*t=6*(-t) by ring,show (6:ℝ)=6 by norm_num]
        rw [show Real.exp (6*(-t))=Real.exp (-t)^6 by
          rw [←Real.exp_natCast_mul]; push_cast; rfl]
      _=v^6 := by rw [←hv]
  have hsVal : s=sVal v := by rw [hS,huv]; rfl
  have hbVal : B=bVal v := by rw [hB,huv,hRv]; rfl
  have hmVal : M=mVal v := by rw [hM]; rfl
  have hscale : 1-Real.exp (-2*t)=s := by rw [←hU,hS]
  have hscl : scale t=s := by unfold scale; exact hscale
  have hfc : fisherClock 3 t=s-B := by
    rw [fisherClock,←hU,←hR,←hS]
    norm_num [order]
    rw [←hB]
  have hbandLo : bandClock 3 (1/5) t=s-(4/5)*B := by
    rw [bandClock,hfc,hscale]
    norm_num
    ring
  have hdrift : Chord.driftWidth 3 t=B := by
    rw [Chord.driftWidth_eq,←hU,←hR]
    norm_num [order]
    rw [←hB]
  have htop : (3:ℝ)/order 3=1+1/2 := by norm_num [order]
  have hbandHi : bandClock 3 ((3:ℝ)/order 3) t=s+B/2 := by
    rw [Chord.band_expansion,hfc,htop,hdrift]
    ring
  have hspos : 0<s := by rw [←hscale]; exact (scale_range ht).1
  have hB0 : 0≤B := by
    rw [hbVal]
    unfold bVal
    have hv0 : 0≤v := (Real.exp_pos _).le.trans_eq hv.symm
    have hv1 : v≤1 := by rw [hv]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hv4 : v^4≤1 := by
      calc v^4≤1^4:=pow_le_pow_left₀ hv0 hv1 4
      _=1:=by norm_num
    have hp : v^6≤v^2 := by
      have h:=mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv4)
      nlinarith
    nlinarith
  have hleft : 0<s-(4/5)*B := by
    rw [←hbandLo]
    exact bandClock_pos_of_pos (by omega) (by norm_num) (by norm_num) ht
  have hright : 0<s+B/2 := by linarith
  have hden : 0<(s-(4/5)*B)*(s+B/2) := mul_pos hleft hright
  have hdamp : Chord.damp 3=5 := by norm_num [Chord.damp,order]
  have hexp5 : Real.exp (-(Chord.damp 3)*t)=v^5 := by
    calc
      Real.exp (-(Chord.damp 3)*t)=Real.exp (-5*t) := by rw [hdamp]
      _=Real.exp (-t)^5 := by
        rw [show -5*t=5*(-t) by ring]
        rw [show Real.exp (5*(-t))=Real.exp (-t)^5 by
          rw [←Real.exp_natCast_mul]; push_cast; rfl]
      _=v^5 := by rw [←hv]
  have hW : Real.exp (-(Chord.damp 3)*t)-R=(1/order 3)*M := by
    rw [hexp5,hRv,hM]
    norm_num [order]
    ring
  have hdiff : diffusivity μ i-1=(1/order 3)*(1-T) := by
    rw [diffusivity,hT]
    norm_num [order]
    ring
  have hmean : Chord.meanWidth μ t i=s+(1/order 3)*M*(1-T) := by
    rw [Chord.meanWidth,Chord.angularWidth,Chord.offset,hscl,←hR,hW,hdiff]
    norm_num [order]
    ring
  have hci : chordInfo μ (1/5) ((3:ℝ)/order 3) t i =
      (s-(3/10)*B+(1/2)*M*(T-1))/((s-(4/5)*B)*(s+B/2)) := by
    unfold chordInfo
    rw [hbandLo,hbandHi,hmean]
    norm_num [order]
    ring
  have hM0 : 0≤M := by
    rw [hmVal]
    unfold mVal
    have hv0 : 0≤v := (Real.exp_pos _).le.trans_eq hv.symm
    have hv1 : v≤1 := by rw [hv]; exact Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hv0 _))
      (sub_nonneg.mpr hv1)
  have hcoef : (1/2)*(T-1)≤4/5 := by nlinarith [hTle]
  have hnum : s-(3/10)*B+(1/2)*M*(T-1) ≤
      s-(3/10)*B+(4/5)*M := by
    have hmul := mul_le_mul_of_nonneg_right hcoef hM0
    nlinarith [hmul]
  have hdenEq : (s-(4/5)*B)*(s+B/2)=denVal v := by
    rw [hsVal,hbVal]
    rfl
  have hnumEq : s-(3/10)*B+(4/5)*M=numVal v := by
    rw [hsVal,hbVal,hmVal]
    rfl
  rw [hci,upperVal]
  calc
    (s-(3/10)*B+(1/2)*M*(T-1))/((s-(4/5)*B)*(s+B/2)) ≤
        (s-(3/10)*B+(4/5)*M)/((s-(4/5)*B)*(s+B/2)) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = numVal v/denVal v := by rw [hnumEq,hdenEq]

/-- The actual d=3 regularized slice obeys the sharp short-time source
bound when the initial minimum diffusion is at least one fifth. -/
theorem actual_slice_cost {ν : Curve 3} (hv : MomentFlow ν)
    (hδ : MinDiffusion (ν 0) (1/5)) {t : ℝ} (ht : 0<t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hvlo : 37/50 ≤ Real.exp (-t)) : sliceCost ν n t ≤ 4/3 := by
  have : NeZero 3 := ⟨by omega⟩
  let v := Real.exp (-t)
  let u := v^2
  let s := sVal v
  let R := thermalFactor 3 t
  let B := bVal v
  let M := mVal v
  let T : Fin 3 → ℝ := sourceTemperature ν n
  let I : Fin 3 → ℝ := fun i => info (flowLog ν (regR n) (regS n) t) i
  have hV : v=Real.exp (-t) := rfl
  have hv2 : Real.exp (-2*t)=Real.exp (-t)^2 := by
    rw [show -2*t=(-t)+(-t) by ring,Real.exp_add]
    ring
  have hU : u=Real.exp (-2*t) := by rw [hv2]
  have hS : s=1-u := by rfl
  have hR : R=thermalFactor 3 t := rfl
  have hRv : R=v^6 := by
    have hrate : relaxationRate 3=6 := by norm_num [relaxationRate,order]
    calc
      R=thermalFactor 3 t := hR
      _=Real.exp (-6*t) := by rw [thermalFactor,hrate]
      _=Real.exp (-t)^6 := by
        rw [show -6*t=6*(-t) by ring]
        rw [show Real.exp (6*(-t))=Real.exp (-t)^6 by
          rw [←Real.exp_natCast_mul]; push_cast; rfl]
      _=v^6 := by rw [←hV]
  have hB : B=(u-R)/2 := by
    dsimp [B,bVal]
    rw [show u=v^2 by rfl,hRv]
  have hM : M=2*v^5*(1-v) := by rfl
  have hv1 : v<1 := by
    rw [hV]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hv0 : 37/50≤v := by rw [hV]; exact hvlo
  have hscl : scale t=s := by
    unfold scale
    rw [hv2]
    rfl
  have hvreg : MomentFlow (regularPath ν n) := regularPath_flow hv n
  let μ := regularPath ν n 0
  have hμ : Standard μ := by dsimp [μ]; exact hvreg.normal 0 le_rfl
  have hTeq (i : Fin 3) : diagonal μ i=T i := by
    dsimp [μ,T]
    exact regularPath_temp hv n i
  have hdiag (i : Fin 3) : diagonal (ν 0) i≤13/5 := by
    have hi := hδ.2.2 i
    rw [diffusivity] at hi
    norm_num [order] at hi
    nlinarith
  have hTle (i : Fin 3) : T i≤13/5 := by
    have hrs := rescaling_reg n
    have hr2 : (regR n)^2≤1 := by nlinarith [hrs.2.1,hrs.2.2]
    have hmul := mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg (regR n))
    unfold T sourceTemperature
    nlinarith [hrs.2.2,hmul]
  have hδμ : MinDiffusion μ (1/5) := by
    refine ⟨by norm_num,by norm_num,fun i=>?_⟩
    rw [diffusivity,hTeq i]
    norm_num [order]
    nlinarith [hTle i]
  obtain ⟨hT0,hTsum,hIlower,_⟩ := physical_signed_source (by omega) hv ht.le n hr
  have hI0 (i : Fin 3) : 0≤I i := by
    dsimp [I]
    exact energy_nonneg _ _
  have hIbase (i : Fin 3) : 1/(1-v^6+v^6*T i)≤I i := by
    have heq : 1-R+R*T i=1-v^6+v^6*T i := by rw [hRv]
    rw [←heq]
    simpa [I] using hIlower i
  obtain ⟨_,hTop,hMax⟩ := chord_top (by omega) hμ hδμ
  have hTest (i : Fin 3) : TestCap (regularPath ν n t) i
      (chordInfo μ (1/5) ((3:ℝ)/order 3) t i) := by
    exact chord_measure_test hvreg (μ:=μ) rfl hδμ (by norm_num [order]) hTop hMax ht i
  have hIupper (i : Fin 3) : I i≤upperVal v := by
    have hc := actual_chord_upper ht hV hU hS hR hB hM (hTeq i) (hTle i)
    have hp : Prepared (flowLog ν (regR n) (regS n) t) :=
      ⟨hr.smooth,hr.velocity,hr.score,hr.hess,hr.spin,hr.grad⟩
    have heq : law (flowLog ν (regR n) (regS n) t)=regularPath ν n t := by
      change law (logMix (ν t) (regR n) (regS n))=
        densityMeasure (mix (ν t) (regR n) (regS n))
      exact (hv.normal t ht.le).measure_mix (regR n) (rescaling_reg n).2.1 |>.symm
    have : IsProbabilityMeasure (ν t) := (hv.normal t ht.le).prob
    have : IsProbabilityMeasure (law (flowLog ν (regR n) (regS n) t)) :=
      prob_logMix (μ:=ν t) (r:=regR n) (s:=regS n) (rescaling_reg n).2.1
    have hinfo := compact_score_test_bound hp i _ (fun φ hφ hc => by
      rw [heq]
      exact hTest i φ hφ hc)
    exact hinfo.trans hc
  have hsource := d3_source_bound hv0 hv1 T I hT0 hTsum hTle hI0 hIbase hIupper
  have hthermal : thermalFactor 3 t*Real.exp (2*t)^2=v^2 := by
    have he2 : Real.exp (2*t)^2=Real.exp (4*t) := by
      calc
        Real.exp (2*t)^2=Real.exp (2*t)*Real.exp (2*t) := by ring
        _=Real.exp (2*t+2*t) := by rw [←Real.exp_add]
        _=Real.exp (4*t) := by congr 1; ring
    calc
      thermalFactor 3 t*Real.exp (2*t)^2=
          Real.exp (-(6:ℝ)*t)*Real.exp (4*t) := by
            rw [thermalFactor,he2]
            norm_num [relaxationRate,order]
      _=Real.exp (-2*t) := by rw [←Real.exp_add]; congr 1; ring
      _=Real.exp (-t)^2 := hv2
      _=v^2 := by rw [←hV]
  have hAxis (i : Fin 3) :
      loadAxis ν n t i=(3/2)*v^2*s^2*I i := by
    unfold loadAxis
    rw [hthermal,hscl]
    norm_num [order]
    simp [I]
  have hload := signed_load hv ht n hr
  have hloadEq : (∑ i,(3*T i-5/2)*loadAxis ν n t i)=
      2*((3/4)*v^2*s^2*(∑ i,(3*T i-5/2)*I i)) := by
    calc
      (∑ i,(3*T i-5/2)*loadAxis ν n t i)=
          ∑ i,((3/2)*v^2*s^2)*((3*T i-5/2)*I i) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hAxis i]
        ring
      _=((3/2)*v^2*s^2)*(∑ i,(3*T i-5/2)*I i) := by rw [Finset.mul_sum]
      _=2*((3/4)*v^2*s^2*(∑ i,(3*T i-5/2)*I i)) := by ring
  have hcost : sliceCost ν n t≤
      (3/4)*v^2*s^2*(∑ i,(3*T i-5/2)*I i) := by
    have hq : 0<order 3 := by norm_num [order]
    apply le_of_mul_le_mul_left _ hq
    calc
      order 3*sliceCost ν n t≤∑ i,(3*T i-5/2)*loadAxis ν n t i := hload
      _=order 3*((3/4)*v^2*s^2*(∑ i,(3*T i-5/2)*I i)) := by
        rw [hloadEq]
        norm_num [order]
  exact le_of_lt (lt_of_le_of_lt hcost (by simpa [s] using hsource))

private theorem exp_lower_of_scale {t : ℝ}
    (hs : scale t ≤ 1131/2500) : 37/50 ≤ Real.exp (-t) := by
  have hsq : Real.exp (-t)^2=Real.exp (-2*t) := by
    rw [show -2*t=(-t)+(-t) by ring,Real.exp_add]
    ring
  have hscale : scale t=1-Real.exp (-t)^2 := by
    unfold scale
    rw [hsq]
  have hsqlo : (37/50)^2 ≤ Real.exp (-t)^2 := by
    rw [hscale] at hs
    norm_num at hs ⊢
    linarith
  by_contra hn
  have hlt : Real.exp (-t)<37/50 := lt_of_not_ge hn
  have hp := mul_lt_mul_of_pos_right hlt (by positivity : 0<Real.exp (-t)+37/50)
  nlinarith [hsqlo,hp]

/-- The t=0 endpoint is handled by the existing cost criterion, which first
regularizes the initial law and then removes that regularization by l.s.c. -/
theorem early_cap {ν : Curve 3} (hv : MomentFlow ν)
    (hδ : MinDiffusion (ν 0) (1/5)) {t : ℝ} (ht : 0<t)
    (hs : scale t ≤ 1131/2500) : ScaledD ν t ≤ 4 := by
  have hcap : ScaledD ν t≤(3:ℝ)+1 :=
    cost_criterion hv ht (k:=1) (by norm_num) (by
      intro x hx hxt n M U Y hreg hvalue
      have hsx : scale x≤1131/2500 := (scale_order.mpr hxt).trans hs
      have hslice := actual_slice_cost hv hδ hx n hreg (exp_lower_of_scale hsx)
      dsimp only [sliceCost,sliceValue,M,U,Y] at hslice ⊢
      nlinarith [hslice,hvalue])
  nlinarith [hcap]

def gate : ℝ := -Real.log (37/50)

theorem gate_pos : 0<gate := neg_pos.mpr (Real.log_neg (by norm_num) (by norm_num))

theorem gate_scale : scale gate=1131/2500 := by
  rw [scale,gate]
  have he : Real.exp (-2*(-Real.log (37/50)))=(37/50)^2 := by
    calc
      Real.exp (-2*(-Real.log (37/50)))=
          Real.exp (Real.log (37/50)+Real.log (37/50)) := by congr 1; ring
      _=Real.exp (Real.log (37/50))*Real.exp (Real.log (37/50)) := Real.exp_add _ _
      _=(37/50)*(37/50) := by rw [Real.exp_log (by norm_num)]
      _=(37/50)^2 := by ring
  rw [he]
  norm_num

/-- For every actual three-dimensional moment flow with initial minimum
diffusivity at least 1/5, the d+1 cap holds at every positive time. -/
theorem cap_all {ν : Curve 3} (hv : MomentFlow ν)
    (hδ : MinDiffusion (ν 0) (1/5)) {t : ℝ} (ht : 0<t) : ScaledD ν t≤4 := by
  by_cases hsmall : scale t≤1131/2500
  · exact early_cap hv hδ ht hsmall
  · have hlate : gate≤t := by
      apply scale_order.mp
      rw [gate_scale]
      exact (lt_of_not_ge hsmall).le
    have hstart : ScaledD ν gate≤4 :=
      early_cap hv hδ gate_pos (by rw [gate_scale])
    exact FastLateD3.actual_continue hv gate_pos hlate gate_scale.ge hstart

end FastLateD3Min
end
end Landau.Sharp
