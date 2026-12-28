module
public import Sharp.Middle28D3MinDiff

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval BigOperators
open Landau.Dynamics Landau.Velocity.Atom
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace FastLateD3Scale

def sVal (v : ℝ) := 1-v^2
def bVal (v : ℝ) := (v^2-v^6)/2
def mVal (v : ℝ) := 2*v^5*(1-v)
def aVar (d v : ℝ) := sVal v-(1-d)*bVal v
def nVar (d v : ℝ) := sVal v+(d-1/2)*bVal v+(1-d)*mVal v
def uVal (v : ℝ) := sVal v+bVal v/2
def upperVar (d v : ℝ) := nVar d v/(aVar d v*uVal v)

def gapPoly (v : ℝ) :=
  (4/3)*(aVar ((9/4)*sVal v) v*uVal v)*(6-v^6) -
    (3/4)*v^2*(sVal v)^2*((13/2)*nVar ((9/4)*sVal v) v*(6-v^6)-30*aVar ((9/4)*sVal v) v*uVal v)

def bernCoeffs : List ℝ :=
  [15/2,38383/3400,43224503/2720000,16924305343/816000000,
   18185722177481/714000000000,42633038737057/1428000000000,
   48221708448527729/1428000000000000,1667393743336304507/44880000000000000,
   140222378976550419907/3506250000000000000,
   5933101960356918908581/140250000000000000000,
   618788726291202008680669/14025000000000000000000,
   40595473434488175773765609/892500000000000000000000,
   43179649428143588408269337/929687500000000000000000,
   87482188694092145962230563707/1859375000000000000000000000,
   3929879444955330787420505913/83007812500000000000000000,
   1572890421555248262098161194411/33203125000000000000000000000,
   19579063296000519070999664042979/415039062500000000000000000000,
   114224175008800775320186279014939/2441406250000000000000000000000]

def bernAux : List ℝ → ℕ → ℕ → ℝ → ℝ
  | [], _, _, _ => 0
  | c::cs, n, i, y =>
      c*(Nat.choose n i:ℝ)*y^i*(1-y)^(n-i)+bernAux cs n (i+1) y

def bernEval (y : ℝ) := bernAux bernCoeffs 17 0 y

theorem bern_identity (y : ℝ) :
    gapPoly (1-y) = y^3*bernEval ((50/13)*y) := by
  norm_num [gapPoly,sVal,bVal,mVal,aVar,nVar,uVal,bernEval,bernAux,bernCoeffs,Nat.choose]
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
  have hcoeff : ∀ c ∈ bernCoeffs, 0 ≤ c := by norm_num [bernCoeffs]
  by_cases hyone : y=1
  · subst y
    norm_num [bernEval,bernAux,bernCoeffs,Nat.choose]
  have hylt : y<1 := lt_of_le_of_ne hy1 hyone
  have hpos : 0<1-y := by linarith
  have htail : 0≤bernAux bernCoeffs.tail 17 1 y := by
    apply bernAux_nonneg
    · intro c hc
      exact hcoeff c (List.mem_of_mem_tail hc)
    · exact hy0
    · exact hy1
  change 0<bernAux bernCoeffs 17 0 y
  rw [bernCoeffs,bernAux]
  norm_num [Nat.choose]
  have hhead : 0<(15:ℝ)/2*(1-y)^17 := by positivity
  exact add_pos_of_pos_of_nonneg (by simpa using hhead) htail

theorem gap_pos {v : ℝ} (hv0 : 37/50≤v) (hv1 : v<1) : 0<gapPoly v := by
  let y:=1-v
  have hy0 : 0≤y := by dsimp [y]; linarith
  have hy1 : y≤13/50 := by dsimp [y]; linarith
  have hv : v=1-y := by dsimp [y]; ring
  rw [hv,bern_identity]
  have harg0 : 0≤(50/13)*y := by positivity
  have harg1 : (50/13)*y≤1 := by nlinarith
  exact mul_pos (by positivity) (bern_positive harg0 harg1)

theorem geometry {v : ℝ} (hv0 : 37/50≤v) (hv1 : v<1) :
    0<sVal v ∧ 0≤bVal v ∧ bVal v≤sVal v ∧ 0≤mVal v ∧
      0<uVal v ∧ 0<(1-v^6) ∧ 0<sVal v-bVal v := by
  have hv0' : 0≤v := by linarith
  have hv1' : v≤1 := hv1.le
  have hv2 : v^2≤1 := by nlinarith
  have hv2lt : v^2<1 := by
    have hmul:=mul_lt_mul_of_pos_right hv1 (by linarith : 0<v)
    nlinarith
  have hv6 : v^6≤v^2 := by
    have hp : v^4≤1 := by nlinarith [sq_nonneg (v^2)]
    nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hp)]
  have hs : 0<sVal v := by unfold sVal; nlinarith
  have hb : 0≤bVal v := by unfold bVal; nlinarith
  have hratio : (1/2)*v^2*(1+v^2)≤1 := by
    have h:=mul_le_mul_of_nonneg_right hv2 (by positivity : 0≤1+v^2)
    nlinarith [h]
  have hbs : bVal v≤sVal v := by
    unfold bVal sVal
    have he : 1-v^2-(v^2-v^6)/2=(1-v^2)*(1-v^2*(1+v^2)/2) := by ring
    have hp : 0≤(1-v^2)*(1-v^2*(1+v^2)/2) :=
      mul_nonneg (by linarith [hv2]) (by linarith [hratio])
    rw [←sub_nonneg,he]
    exact hp
  have hratio' : (1/2)*v^2*(1+v^2)<1 := by
    have hp:=mul_lt_mul_of_pos_right hv2lt (by positivity : 0<1+v^2)
    nlinarith [hp]
  have hsgap : 0<sVal v-bVal v := by
    unfold sVal bVal
    have he : 1-v^2-(v^2-v^6)/2=(1-v^2)*(1-v^2*(1+v^2)/2) := by ring
    rw [he]
    exact mul_pos (by linarith) (by linarith [hratio'])
  have hm : 0≤mVal v := by unfold mVal; positivity
  have hu : 0<uVal v := by unfold uVal; nlinarith
  have h6 : 0<1-v^6 := by nlinarith [hv6,hv2lt]
  exact ⟨hs,hb,hbs,hm,hu,h6,hsgap⟩

theorem upper_den_pos {v d : ℝ} (hv0 : 37/50≤v) (hv1 : v<1) (hd : 0≤d) :
    0<aVar d v*uVal v := by
  obtain ⟨hs,hb,hbs,_,hu,_,hsgap⟩:=geometry hv0 hv1
  have ha : 0<aVar d v := by
    unfold aVar
    rw [show sVal v-(1-d)*bVal v=sVal v-bVal v+d*bVal v by ring]
    have h1 : 0<sVal v-bVal v := hsgap
    have hprod : 0≤d*bVal v := mul_nonneg hd (by linarith)
    linarith
  exact mul_pos ha hu

theorem upper_mono {v d₁ d₂ : ℝ} (hv0 : 37/50≤v) (hv1 : v<1)
    (hd₁ : 0≤d₁) (hd12 : d₁≤d₂) : upperVar d₂ v≤upperVar d₁ v := by
  obtain ⟨hs,hb,hbs,hm,hu,_,hsgap⟩:=geometry hv0 hv1
  have ha₁ : 0<aVar d₁ v := by
    unfold aVar
    rw [show sVal v-(1-d₁)*bVal v=sVal v-bVal v+d₁*bVal v by ring]
    have h1 : 0<sVal v-bVal v := hsgap
    have hprod : 0≤d₁*bVal v := mul_nonneg hd₁ hb
    nlinarith
  have ha₂ : 0<aVar d₂ v := by
    have hd₂ : 0≤d₂ := le_trans hd₁ hd12
    unfold aVar
    rw [show sVal v-(1-d₂)*bVal v=sVal v-bVal v+d₂*bVal v by ring]
    have h1 : 0<sVal v-bVal v := hsgap
    have hprod : 0≤d₂*bVal v := mul_nonneg hd₂ hb
    nlinarith
  have hden₁ : 0<aVar d₁ v*uVal v := mul_pos ha₁ hu
  have hden₂ : 0<aVar d₂ v*uVal v := mul_pos ha₂ hu
  rw [upperVar,upperVar]
  rw [div_le_div_iff₀ hden₂ hden₁]
  have hident : nVar d₁ v*aVar d₂ v-nVar d₂ v*aVar d₁ v =
      (d₂-d₁)*((bVal v)^2/2+bVal v*mVal v+(sVal v-bVal v)*mVal v) := by
    unfold nVar aVar
    ring
  have hC : 0≤(bVal v)^2/2+bVal v*mVal v+(sVal v-bVal v)*mVal v := by
    have h1:=mul_nonneg hb hm
    have h2:=mul_nonneg (by linarith : 0≤sVal v-bVal v) hm
    positivity
  have hprod:=mul_nonneg (sub_nonneg.mpr hd12) hC
  have hU : 0≤(nVar d₁ v*aVar d₂ v-nVar d₂ v*aVar d₁ v)*uVal v := by
    rw [hident]
    exact mul_nonneg hprod hu.le
  nlinarith [hU]

theorem lowerVar {v d : ℝ} (hv0 : 37/50≤v) (hv1 : v<1)
    (hd0 : 0≤d) (hd1 : d≤1) :
    6/(6-v^6)≤upperVar d v := by
  obtain ⟨hs,hb,hbs,hm,hu,h6,hsgap⟩:=geometry hv0 hv1
  have ha : 0<aVar d v := by
    unfold aVar
    rw [show sVal v-(1-d)*bVal v=sVal v-bVal v+d*bVal v by ring]
    have h1 : 0<sVal v-bVal v := hsgap
    have hprod : 0≤d*bVal v := mul_nonneg hd0 hb
    nlinarith
  have hden : 0<aVar d v*uVal v := mul_pos ha hu
  have hlin : sVal v*nVar d v-aVar d v*uVal v =
      (1-d)*(sVal v*mVal v+(bVal v)^2/2) := by
    unfold nVar aVar uVal
    ring
  have hlin0 : 0≤sVal v*nVar d v-aVar d v*uVal v := by
    rw [hlin]
    have hb2 : 0≤(bVal v)^2/2 := by positivity
    have hinner : 0≤sVal v*mVal v+(bVal v)^2/2 :=
      add_nonneg (mul_nonneg hs.le hm) hb2
    exact mul_nonneg (sub_nonneg.mpr hd1) hinner
  have hL : 1/sVal v≤upperVar d v := by
    unfold upperVar
    rw [div_le_div_iff₀ hs hden]
    nlinarith [hlin0]
  have hA : 1-v^6≤1 := by nlinarith [sq_nonneg (v^3)]
  have hJ : 6/(6-v^6)≤1/(1-v^6) := by
    have hq : 0<6-v^6 := by linarith
    rw [div_le_div_iff₀ hq h6]
    nlinarith [hA]
  have hsA : sVal v≤1-v^6 := by
    unfold bVal at hb
    unfold sVal
    nlinarith [hb]
  exact hJ.trans ((one_div_le_one_div_of_le hs hsA).trans hL)

theorem scalar_min {v : ℝ} (hv0 : 37/50≤v) (hv1 : v<1) :
    (3/4)*v^2*(sVal v)^2*((13/2)*upperVar ((9/4)*sVal v) v-
      5*(6/(6-v^6))) < 4/3 := by
  have hs0 : 0≤sVal v := (geometry hv0 hv1).1.le
  have hd : 0≤(9/4)*sVal v := mul_nonneg (by norm_num) hs0
  have hden := upper_den_pos (v:=v) (d:=(9/4)*sVal v) hv0 hv1 hd
  have hq : 0<6-v^6 := by
    have h6 := (geometry hv0 hv1).2.2.2.2.2.1
    linarith
  have ha : 0<aVar ((9/4)*sVal v) v := by
    have hsgap := (geometry hv0 hv1).2.2.2.2.2.2
    unfold aVar
    rw [show sVal v-(1-(9/4)*sVal v)*bVal v=
      sVal v-bVal v+((9/4)*sVal v)*bVal v by ring]
    have hb := (geometry hv0 hv1).2.1
    exact lt_of_lt_of_le hsgap (by linarith [mul_nonneg (by positivity : 0≤(9/4)*sVal v) hb])
  have hu : 0<uVal v := (geometry hv0 hv1).2.2.2.2.1
  have hg:=gap_pos hv0 hv1
  have hparam : sVal v*(9/4)=(9/4)*sVal v := by ring
  have ha' : 0<aVar (sVal v*(9/4)) v := by rw [hparam]; exact ha
  have hden' : 0<aVar (sVal v*(9/4)) v*uVal v := mul_pos ha' hu
  have hp : 0< aVar ((9/4)*sVal v) v*uVal v*(6-v^6) := mul_pos hden hq
  have hidentity :
      (4/3-(3/4)*v^2*(sVal v)^2*((13/2)*upperVar ((9/4)*sVal v) v-
        5*(6/(6-v^6))))*(aVar ((9/4)*sVal v) v*uVal v*(6-v^6))=gapPoly v := by
    rw [gapPoly]
    unfold upperVar
    field_simp [ne_of_gt hden',ne_of_gt hq,ne_of_gt ha',ne_of_gt hu]
    have hcancel' : aVar (sVal v*(9/4)) v*(aVar (sVal v*(9/4)) v)⁻¹=1 :=
      mul_inv_cancel₀ (ne_of_gt ha')
    have hparam2 : sVal v*9/4=sVal v*(9/4) := by ring
    simp_rw [hparam2]
    linear_combination
      (-702*(sVal v)^2*v^2*nVar (sVal v*(9/4)) v+
        117*(sVal v)^2*v^8*nVar (sVal v*(9/4)) v)*hcancel'
  have heq : 4/3-(3/4)*v^2*(sVal v)^2*((13/2)*upperVar ((9/4)*sVal v) v-
      5*(6/(6-v^6))) = gapPoly v/(aVar ((9/4)*sVal v) v*uVal v*(6-v^6)) := by
    apply (eq_div_iff (ne_of_gt hp)).2
    exact hidentity
  have hdiff : 0<4/3-(3/4)*v^2*(sVal v)^2*((13/2)*upperVar ((9/4)*sVal v) v-
      5*(6/(6-v^6))) := by rw [heq]; exact div_pos hg hp
  linarith

theorem positive_coeff_sum_bound {T : Fin 3→ℝ}
    (hT0 : ∀ i, 0≤T i) (hTsum : ∑ i,T i=3) (hTmax : ∀ i,T i≤3) :
    ∑ i,max (3*T i-5/2) 0≤13/2 := by
  have hsumT : T ⟨0,by omega⟩+(T ⟨1,by omega⟩+T ⟨2,by omega⟩)=3 := by
    simpa [Fin.sum_univ_succ] using hTsum
  have hsumC : (3*T ⟨0,by omega⟩-5/2)+(3*T ⟨1,by omega⟩-5/2)+
      (3*T ⟨2,by omega⟩-5/2)=3/2 := by nlinarith [hsumT]
  have hmaxC (i : Fin 3) : 3*T i-5/2≤13/2 := by nlinarith [hTmax i]
  have hminC (i : Fin 3) : -(5/2)≤3*T i-5/2 := by nlinarith [hT0 i]
  have hsumMax : (∑ i,max (3*T i-5/2) 0)=
      max (3*T ⟨0,by omega⟩-5/2) 0+
      max (3*T ⟨1,by omega⟩-5/2) 0+
      max (3*T ⟨2,by omega⟩-5/2) 0 := by
    simp [Fin.sum_univ_succ]
    ring
  rw [hsumMax]
  by_cases h0 : 0≤3*T ⟨0,by omega⟩-5/2 <;>
  by_cases h1 : 0≤3*T ⟨1,by omega⟩-5/2 <;>
  by_cases h2 : 0≤3*T ⟨2,by omega⟩-5/2
  · rw [max_eq_left h0,max_eq_left h1,max_eq_left h2]
    linarith [hsumC]
  · have hn2:=le_of_lt (lt_of_not_ge h2)
    rw [max_eq_left h0,max_eq_left h1,max_eq_right hn2]
    linarith [hsumC,hminC ⟨2,by omega⟩]
  · have hn1:=le_of_lt (lt_of_not_ge h1)
    rw [max_eq_left h0,max_eq_right hn1,max_eq_left h2]
    linarith [hsumC,hminC ⟨1,by omega⟩]
  · have hn1:=le_of_lt (lt_of_not_ge h1)
    have hn2:=le_of_lt (lt_of_not_ge h2)
    rw [max_eq_left h0,max_eq_right hn1,max_eq_right hn2]
    linarith [hmaxC ⟨0,by omega⟩]
  · have hn0:=le_of_lt (lt_of_not_ge h0)
    rw [max_eq_right hn0,max_eq_left h1,max_eq_left h2]
    linarith [hsumC,hminC ⟨0,by omega⟩]
  · have hn0:=le_of_lt (lt_of_not_ge h0)
    have hn2:=le_of_lt (lt_of_not_ge h2)
    rw [max_eq_right hn0,max_eq_left h1,max_eq_right hn2]
    linarith [hmaxC ⟨1,by omega⟩]
  · have hn0:=le_of_lt (lt_of_not_ge h0)
    have hn1:=le_of_lt (lt_of_not_ge h1)
    rw [max_eq_right hn0,max_eq_right hn1,max_eq_left h2]
    linarith [hmaxC ⟨2,by omega⟩]
  · have hn0:=le_of_lt (lt_of_not_ge h0)
    have hn1:=le_of_lt (lt_of_not_ge h1)
    have hn2:=le_of_lt (lt_of_not_ge h2)
    rw [max_eq_right hn0,max_eq_right hn1,max_eq_right hn2]
    linarith [hsumC]

/-- A source bound with a time-dependent minimum diffusivity. The only
    polynomial input is `scalar_min`; the coefficient sum uses the exact
    three-dimensional temperature trace. -/
theorem source_bound {v d : ℝ} (hv0 : 37/50≤v) (hv1 : v<1)
    (hd0 : 0≤d) (hd1 : d≤1) (hdscale : (9/4)*sVal v≤d)
    (T I : Fin 3→ℝ) (hT0 : ∀ i, 0≤T i) (hTsum : ∑ i,T i=3)
    (hTmax : ∀ i,T i≤3) (hI0 : ∀ i, 0≤I i)
    (hIlower : ∀ i, 1/(1-v^6+v^6*T i)≤I i)
    (hIupper : ∀ i,I i≤upperVar d v) :
    (3/4)*v^2*(sVal v)^2*(∑ i,(3*T i-5/2)*I i)<4/3 := by
  have hLJ:=lowerVar hv0 hv1 hd0 hd1
  have hL0 : 0≤upperVar d v := by linarith [hIupper ⟨0,by omega⟩,hI0 ⟨0,by omega⟩]
  let J:=6/(6-v^6)
  let L:=upperVar d v
  have hterm (i : Fin 3) : (3*T i-5/2)*I i≤
      max (3*T i-5/2) 0*L+((3*T i-5/2)-max (3*T i-5/2) 0)*J := by
    by_cases hi : 0≤3*T i-5/2
    · simp [hi,L]
      exact mul_le_mul_of_nonneg_left (hIupper i) hi
    · have hic : 3*T i-5/2<0:=lt_of_not_ge hi
      have hTlow : T i<5/6:=by nlinarith [hic]
      have h6 : 0<1-v^6:=(geometry hv0 hv1).2.2.2.2.2.1
      have hv6 : 0≤v^6:=by positivity
      have hden : 0<1-v^6+v^6*T i:=add_pos_of_pos_of_nonneg h6 (mul_nonneg hv6 (hT0 i))
      have hJ : J≤1/(1-v^6+v^6*T i):=by
        have hdenle : 1-v^6+v^6*T i≤(6-v^6)/6:=by nlinarith [hTlow]
        have hq : 0<6-v^6:=by linarith
        calc
          J=1/((6-v^6)/6):=by dsimp [J];field_simp
          _≤1/(1-v^6+v^6*T i):=one_div_le_one_div_of_le hden hdenle
      simp [le_of_lt hic,J]
      exact (mul_le_mul_of_nonpos_left (hIlower i) (le_of_lt hic)).trans
        (mul_le_mul_of_nonpos_left hJ (le_of_lt hic))
  have hsum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>hterm i)
  have hsumc : ∑ i,(3*T i-5/2)=3/2:=by
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,hTsum]
    simp
    ring
  have hP:=positive_coeff_sum_bound hT0 hTsum hTmax
  have hPdef : ∑ i,max (3*T i-5/2) 0=
      ∑ i,(3*T i-5/2)+∑ i,(max (3*T i-5/2) 0-(3*T i-5/2)):=by
    rw [←Finset.sum_add_distrib]
    congr 1
    ext i
    ring
  have hPge : 3/2≤∑ i,max (3*T i-5/2) 0:=by
    rw [hPdef,hsumc]
    have hnonneg : 0≤∑ i : Fin 3,(max (3*T i-5/2) 0-(3*T i-5/2)):=by
      apply Finset.sum_nonneg
      intro i hi
      exact sub_nonneg.mpr (le_max_left _ _)
    linarith
  have hsum' : (∑ i,(3*T i-5/2)*I i)≤(13/2)*L-5*J:=by
    have hlin : (L-J)*(∑ i,max (3*T i-5/2) 0)+(3/2)*J≤(13/2)*L-5*J:=by
      have hLJ' : J≤L := by dsimp [J,L]; exact hLJ
      have hmul:=mul_le_mul_of_nonneg_left hP (sub_nonneg.mpr hLJ')
      dsimp [L,J]
      nlinarith [hmul]
    calc
      (∑ i,(3*T i-5/2)*I i)≤∑ i,(max (3*T i-5/2) 0*L+
          ((3*T i-5/2)-max (3*T i-5/2) 0)*J):=hsum
      _=(L-J)*(∑ i,max (3*T i-5/2) 0)+(3/2)*J:=by
        rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,Finset.sum_sub_distrib,hsumc]
        ring
      _≤(13/2)*L-5*J:=hlin
  have hscale_nonneg : 0≤(3/4)*v^2*(sVal v)^2:=by positivity
  have hs : 0≤sVal v := (geometry hv0 hv1).1.le
  have hdmin : 0≤(9/4)*sVal v:=by positivity
  have hmon:=upper_mono hv0 hv1 hdmin hdscale
  have hscalar:=scalar_min hv0 hv1
  have hfinal : (3/4)*v^2*(sVal v)^2*((13/2)*L-5*J)<4/3:=by
    have :=mul_le_mul_of_nonneg_left hmon (by norm_num : 0≤(13/2:ℝ))
    have htrans : (13/2)*L-5*J≤(13/2)*upperVar ((9/4)*sVal v) v-
        5*(6/(6-v^6)):=by dsimp [L,J];nlinarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left htrans hscale_nonneg) hscalar
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum' hscale_nonneg) (by simpa [L,J] using hfinal)

end FastLateD3Scale
end
end Landau.Sharp
