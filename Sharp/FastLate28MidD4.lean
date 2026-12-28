module
public import Sharp.FastLate28Actual
public import Sharp.FourClocks
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval BigOperators
open Landau.Dynamics Landau.Velocity.Atom
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000

namespace FastLateD4

def poly24 (x : ℝ) :=
  3375 - 2400*x^2 - 8100*x^3 - 840*x^5 + 4320*x^6 + 18375*x^8 - 34200*x^9 +
  44640*x^10 - 21120*x^11 + 68400*x^12 - 106680*x^13 + 7200*x^14 -
  34200*x^15 + 77685*x^16 + 34200*x^17 - 30720*x^18 - 16860*x^19 -
  68400*x^20 + 61440*x^21 + 34200*x^23 - 30315*x^24

def bern24 : List ℝ :=
  [3375, 3375, 155025/46, 108766125/32384, 27031725/8096,
   857320785/259072, 28149655815/8614144, 15816220245/4922368,
   16834574900655/5355536384, 130975104117375/42844291072,
   7905851442765/2677768192, 38554717506255/13632274432,
   330792381109845/123283177472, 17564786959820985/6979724509184,
   6383166464980395/2742034628608, 371620511545530015/175490216230912,
   662354694811226925/350980432461824, 135397058095744965/82583631167488,
   398807006166302805/289042709086208, 1085992436936227185/973617546395648,
   52129303208799165/60851096649728, 3892840885569915/6322191859712,
   27847656738135/68719476736, 16547984454525435/70368744177664,
   30992913463939605/281474976710656]

def bernAux : List ℝ → ℕ → ℕ → ℝ → ℝ
  | [], _, _, _ => 0
  | c::cs, n, i, y =>
      c * (Nat.choose n i : ℝ) * y^i * (1-y)^(n-i) + bernAux cs n (i+1) y

def bernEval (y : ℝ) := bernAux bern24 24 0 y

theorem bern_identity (y : ℝ) : poly24 ((3/4)*y) = bernEval y := by
  norm_num [poly24, bernEval, bernAux, bern24, Nat.choose]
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
      exact hc z (by simp [hz])
    simp only [bernAux]
    apply add_nonneg
    · have hy' : 0 ≤ 1-y := by linarith
      positivity
    · exact ih (i+1) htail

theorem bern_positive {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 < bernEval y := by
  have hcoeff : ∀ c ∈ bern24, 0 ≤ c := by
    norm_num [bern24]
  by_cases hyone : y = 1
  · subst y
    norm_num [bernEval, bernAux, bern24, Nat.choose]
  have hylt : y < 1 := lt_of_le_of_ne hy1 hyone
  have hpos : 0 < 1-y := by linarith
  have htail : 0 ≤ bernAux bern24.tail 24 1 y := by
    apply bernAux_nonneg
    · intro c hc
      exact hcoeff c (List.mem_of_mem_tail hc)
    · exact hy0
    · exact hy1
  change 0 < bernAux bern24 24 0 y
  rw [bern24, bernAux]
  norm_num [Nat.choose]
  have hhead : 0 < (3375:ℝ) * (1-y)^24 := mul_pos (by norm_num) (pow_pos hpos _)
  exact add_pos_of_pos_of_nonneg (by simpa using hhead) htail

theorem poly24_pos {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3/4) : 0 < poly24 x := by
  let y := (4/3)*x
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by
    dsimp [y]
    calc
      (4/3)*x ≤ (4/3)*(3/4) := mul_le_mul_of_nonneg_left hx1 (by norm_num)
      _ = 1 := by norm_num
  have hx : x = (3/4)*y := by dsimp [y]; field_simp
  rw [hx, bern_identity]
  exact bern_positive hy0 hy1

def sval (x : ℝ) := 1-x^3
def aval (x : ℝ) := 1-x^8
def bval (x : ℝ) := (3/5)*(x^3-x^8)
def mval (x : ℝ) := 3*x^7*(1-x)
def den (x : ℝ) := (sval x-bval x)*(sval x+bval x/3)
def lval (x : ℝ) := (sval x-(2/3)*bval x+mval x)/den x
def slope (x : ℝ) := (19/8)*lval x+5/(8*aval x)

theorem d4_constants {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3/4) :
    0 < sval x ∧ sval x ≤ 1 ∧ 0 < aval x ∧ aval x ≤ 1 ∧
    0 ≤ bval x ∧ bval x < sval x ∧ 0 ≤ mval x ∧ 0 < den x ∧
    1/sval x ≤ lval x ∧ 1/aval x ≤ lval x ∧
    3*aval x+5/2*(1-aval x) ≤ slope x*aval x^2 := by
  have hx2 : x^2 ≤ 9/16 := by nlinarith [mul_le_mul_of_nonneg_left hx1 hx0]
  have hx3 : x^3 ≤ 27/64 := by nlinarith [mul_le_mul_of_nonneg_left hx2 hx0]
  have hx5 : x^5 ≤ 243/1024 := by
    have h := pow_le_pow_left₀ hx0 hx1 5
    norm_num at h ⊢
    exact h
  have hx8 : x^8 ≤ 6561/65536 := by
    have h := pow_le_pow_left₀ hx0 hx1 8
    norm_num at h ⊢
    exact h
  have hs : 0 < sval x := by unfold sval; nlinarith
  have hs1 : sval x ≤ 1 := by unfold sval; nlinarith [pow_nonneg hx0 3]
  have ha : 0 < aval x := by unfold aval; nlinarith
  have ha1 : aval x ≤ 1 := by unfold aval; nlinarith [pow_nonneg hx0 8]
  have hpow38 : x^8 ≤ x^3 := by
    calc
      x^8 = x^3*x^5 := by ring
      _ ≤ x^3*1 := mul_le_mul_of_nonneg_left (by nlinarith [hx5]) (by positivity)
      _ = x^3 := by ring
  have hb0 : 0 ≤ bval x := by
    unfold bval
    nlinarith [hpow38]
  have hb1 : bval x < sval x := by
    unfold bval sval
    have hB : (3/5)*(x^3-x^8) ≤ (3/5)*x^3 := by
      have h8 : 0 ≤ x^8 := pow_nonneg hx0 8
      nlinarith [h8]
    nlinarith [hx3,hB]
  have hm0 : 0 ≤ mval x := by
    unfold mval
    have hx7 : 0 ≤ x^7 := by positivity
    have h1x : 0 ≤ 1-x := by nlinarith
    exact mul_nonneg (mul_nonneg (by norm_num) hx7) h1x
  have hdpos : 0 < den x := by
    unfold den
    exact mul_pos (sub_pos.mpr hb1) (add_pos_of_pos_of_nonneg (by linarith [hs]) (by positivity))
  have hAlo : 0 ≤ aval x-sval x := by
    unfold aval sval
    nlinarith [hpow38]
  have hLs : 1/sval x ≤ lval x := by
    apply (div_le_div_iff₀ hs hdpos).2
    have hid : sval x*(sval x-(2/3)*bval x+mval x)-den x =
        sval x*mval x+(bval x)^2/3 := by unfold den; ring
    nlinarith [hid, hm0, sq_nonneg (bval x)]
  have hL : 1/aval x ≤ lval x := by
    apply (div_le_div_iff₀ ha hdpos).2
    have hid : aval x*(sval x-(2/3)*bval x+mval x)-den x =
        (aval x-sval x)*(sval x-(2/3)*bval x) +
          (bval x)^2/3 + aval x*mval x := by unfold den; ring
    have hmid : 0 ≤ sval x-(2/3)*bval x := by nlinarith [hb1]
    nlinarith [hid, hAlo, hmid, sq_nonneg (bval x)]
  have hlin : 0 ≤ slope x*aval x^2-(3*aval x+5/2*(1-aval x)) := by
    have hslope : ((19/8)*(1/sval x)+(5/8)*(1/aval x))*aval x^2 ≤ slope x*aval x^2 := by
      have hscaled : ((19/8)*(1/sval x)+(5/8)*(1/aval x))*aval x^2 ≤
          ((19/8)*lval x+(5/8)*(1/aval x))*aval x^2 :=
        mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul_of_nonneg_left hLs (by norm_num : (0:ℝ) ≤ 19/8))
          le_rfl)
          (sq_nonneg (aval x))
      calc
        _ ≤ ((19/8)*lval x+(5/8)*(1/aval x))*aval x^2 := hscaled
        _ = slope x*aval x^2 := by
          unfold slope
          congr 2
          field_simp [ne_of_gt ha]
    have hrat : 0 ≤ (19*aval x^2/sval x+aval x-20) := by
      have hpoly : 0 ≤ 19-39*x^5+x^8+19*x^13 := by nlinarith [hx5]
      have heq : 19*aval x^2/sval x+aval x-20 =
          x^3*(19-39*x^5+x^8+19*x^13)/sval x := by
        unfold aval sval
        have hdenx : 1-x^3 ≠ 0 := by nlinarith [hs]
        field_simp [hdenx]
        ring
      rw [heq]
      exact div_nonneg (mul_nonneg (pow_nonneg hx0 3) hpoly) hs.le
    have hbase : 0 ≤ ((19/8)*(1/sval x)+(5/8)*(1/aval x))*aval x^2-
        (3*aval x+5/2*(1-aval x)) := by
      calc
        0 ≤ (1/8)*(19*aval x^2/sval x+aval x-20) := mul_nonneg (by norm_num) hrat
        _ = ((19/8)*(1/sval x)+(5/8)*(1/aval x))*aval x^2-
            (3*aval x+5/2*(1-aval x)) := by
              have hfrac : (5/8)*(1/aval x) = 5/(8*aval x) := by
                field_simp [ne_of_gt ha]
              rw [hfrac]
              field_simp [ne_of_gt hs, ne_of_gt ha]
              ring
    exact hbase.trans (sub_le_sub_right hslope _)
  exact ⟨hs,hs1,ha,ha1,hb0,hb1,hm0,hdpos,hLs,hL,by linarith⟩

theorem d4_scalar_certificate {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3/4) :
    (4/9)*x^2*(sval x)^2*((19/2)*lval x-(15/2)/aval x) < 5/4 := by
  have hc := d4_constants hx0 hx1
  obtain ⟨hs,_,ha,_,_,_,_,hd,_,_⟩ := hc
  have hp := poly24_pos hx0 hx1
  have hidentity :
      (5/4-(4/9)*x^2*(sval x)^2*((19/2)*lval x-(15/2)/aval x)) *
        (2700*den x*aval x) = poly24 x := by
    rw [poly24]
    unfold lval
    field_simp [ne_of_gt hd, ne_of_gt ha]
    unfold den sval aval bval mval
    ring
  have hden : 0 < 2700*den x*aval x := by positivity
  have hgapEq :
      5/4-(4/9)*x^2*(sval x)^2*((19/2)*lval x-(15/2)/aval x) =
        poly24 x/(2700*den x*aval x) := by
    apply (eq_div_iff (ne_of_gt hden)).2
    exact hidentity
  have hgap : 0 < 5/4-(4/9)*x^2*(sval x)^2*((19/2)*lval x-(15/2)/aval x) :=
    hgapEq ▸ div_pos hp hden
  linarith

/-- A dimension-four chord bound with the affine temperature dependence
retained through the high endpoint. -/
theorem d4_chord_point {A L y I : ℝ} (hA : 0 < A) (hA1 : A ≤ 1)
    (hL : 1/A ≤ L) (hy0 : 0 ≤ y) (hy4 : y ≤ 4)
    (hI : 1/(A+(1-A)*y) ≤ I) (hI' : I ≤ L)
    (hlin : 3*A+5/2*(1-A) ≤ ((19/8)*L+5/(8*A))*A^2) :
    (3*y-5/2)*I ≤ ((19/8)*L+5/(8*A))*y-5/(2*A) := by
  have hden : 0 < A+(1-A)*y :=
    add_pos_of_pos_of_nonneg hA (mul_nonneg (sub_nonneg.mpr hA1) hy0)
  by_cases hs : 0 ≤ 3*y-5/2
  · have hgap : (3*y-5/2)*L ≤ ((19/8)*L+5/(8*A))*y-5/(2*A) := by
      have heq : ((19/8)*L+5/(8*A))*y-5/(2*A)-(3*y-5/2)*L =
          (5/8)*(4-y)*(L-1/A) := by ring
      have hprod : 0 ≤ (5/8)*(4-y)*(L-1/A) :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sub_nonneg.mpr hL)
      linarith
    exact (mul_le_mul_of_nonneg_left hI' hs).trans hgap
  · have hs' : 3*y-5/2 ≤ 0 := le_of_not_ge hs
    have hfirst := mul_le_mul_of_nonpos_left hI hs'
    have hnum : 0 ≤ y*(((19/8)*L+5/(8*A))*A^2-(3*A+5/2*(1-A))) +
        ((19/8)*L+5/(8*A))*A*(1-A)*y^2 := by
      apply add_nonneg
      · exact mul_nonneg hy0 (sub_nonneg.mpr hlin)
      · have hL0 : 0 ≤ L := le_trans (by positivity : 0 ≤ (1/A:ℝ)) hL
        have hcoeff : 0 ≤ ((19/8)*L+5/(8*A))*A := by positivity
        exact mul_nonneg (mul_nonneg hcoeff (sub_nonneg.mpr hA1)) (sq_nonneg y)
    have hgap : (3*y-5/2)*(1/(A+(1-A)*y)) ≤
        ((19/8)*L+5/(8*A))*y-5/(2*A) := by
      have heq : ((19/8)*L+5/(8*A))*y-5/(2*A)-
          (3*y-5/2)*(1/(A+(1-A)*y)) =
          (y*(((19/8)*L+5/(8*A))*A^2-(3*A+5/2*(1-A))) +
            ((19/8)*L+5/(8*A))*A*(1-A)*y^2)/(A*(A+(1-A)*y)) := by
        field_simp [ne_of_gt hA,ne_of_gt hden]
        ring
      rw [← sub_nonneg, heq]
      exact div_nonneg hnum (by positivity)
    exact hfirst.trans hgap

/-- Summing the pointwise chord interpolation gives the strict d=4
temperature source margin on the whole certified interval x≤3/4. -/
theorem d4_source_bound {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 3/4)
    (T I : Fin 4 → ℝ) (hT : ∀ i, 0 ≤ T i) (hTsum : ∑ i, T i = 4)
    (hI : ∀ i, 1/(aval x+(1-aval x)*T i) ≤ I i)
    (hI' : ∀ i, I i ≤ lval x) :
    (4/9)*x^2*(sval x)^2*(∑ i, (3*T i-5/2)*I i) < 5/4 := by
  have hc := d4_constants hx0 hx1
  obtain ⟨_,_,hA,hA1,_,_,_,_,hLs,hLa,hlin⟩ := hc
  have hTle (i : Fin 4) : T i ≤ 4 := by
    have h := Finset.single_le_sum (f := T) (fun j _ => hT j) (Finset.mem_univ i)
    rw [hTsum] at h
    exact h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    d4_chord_point (A := aval x) (L := lval x) (y := T i) (I := I i)
      hA hA1 hLa (hT i) (hTle i) (hI i) (hI' i) hlin)
  have hsum' : (∑ i, (3*T i-5/2)*I i) ≤ (19/2)*lval x-(15/2)/aval x := by
    calc
      (∑ i, (3*T i-5/2)*I i) ≤
          ∑ i, (((19/8)*lval x+5/(8*aval x))*T i-5/(2*aval x)) := hsum
      _ = ((19/8)*lval x+5/(8*aval x))*4-4*(5/(2*aval x)) := by
        rw [Finset.sum_sub_distrib,←Finset.mul_sum,hTsum]
        simp
      _ = (19/2)*lval x-(15/2)/aval x := by ring
  have hfactor : 0 ≤ (4/9)*x^2*(sval x)^2 := by positivity
  have hscalar := d4_scalar_certificate hx0 hx1
  calc
    (4/9)*x^2*(sval x)^2*(∑ i, (3*T i-5/2)*I i) ≤
        (4/9)*x^2*(sval x)^2*((19/2)*lval x-(15/2)/aval x) :=
      mul_le_mul_of_nonneg_left hsum' hfactor
    _ < 5/4 := hscalar

private theorem d4_actual_chord_bound {μ : Measure (Space 4)} {i : Fin 4}
    {t u s β R B M L T : ℝ} (ht : 0 < t)
    (hU : u = Real.exp (-2*t)) (hS : s = 1-u)
    (hβ : β = 1/order 4) (hR : R = thermalFactor 4 t)
    (hB : B = (u-R)/(1+2*β))
    (hM : M = u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β)
    (hL : L = (s+β*B-B+M)/((s-B)*(s+β*B)))
    (hT : diagonal μ i = T) (hT' : T ≤ 4) :
    chordInfo μ 0 ((4:ℝ)/order 4) t i ≤ L := by
  have hq : 0 < order 4 := by norm_num [order]
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hqβ : order 4*β = 1 := by rw [hβ]; field_simp
  have htop : (4:ℝ)/order 4 = 1+β := by
    rw [hβ]
    norm_num [order]
  have hu0 : 0 < u := by rw [hU]; exact Real.exp_pos _
  have hu1 : u ≤ 1 := by
    rw [hU]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hrate : relaxationRate 4 = 4+4*β := by
    rw [show relaxationRate 4 = 16/3 by norm_num [relaxationRate,order], hβ]
    norm_num [order]
  have hRexp : thermalFactor 4 t =
      Real.exp (-2*t)^2*Real.exp (-4*β*t) := by
    rw [thermalFactor,hrate]
    rw [show -(4+4*β)*t=(-4*t)+(-4*β*t) by ring,Real.exp_add]
    have hu2 : Real.exp (-4*t)=Real.exp (-2*t)^2 := by
      calc
        Real.exp (-4*t) = Real.exp ((-2*t)+(-2*t)) := by congr 1; ring
        _ = Real.exp (-2*t)*Real.exp (-2*t) := by rw [Real.exp_add]
        _ = Real.exp (-2*t)^2 := by ring
    rw [hu2]
  have hRfast : R = u^2*Real.exp (-4*β*t) := by rw [hR,hRexp,←hU]
  have hRle : R ≤ u := by
    rw [hRfast,hU]
    have h₁ : Real.exp (-4*β*t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hβ0.le ht.le])
    have huSq : (Real.exp (-2*t))^2 ≤ Real.exp (-2*t) := by
      have he0 : 0 ≤ Real.exp (-2*t) := (Real.exp_pos _).le
      have he1 : Real.exp (-2*t) ≤ 1 := by rw [←hU]; exact hu1
      nlinarith
    calc
      Real.exp (-2*t)^2*Real.exp (-4*β*t) ≤ Real.exp (-2*t)^2*1 :=
        mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
      _ ≤ Real.exp (-2*t) := by simpa using huSq
  have hB0 : 0 ≤ B := by rw [hB]; exact div_nonneg (by linarith) (by positivity)
  have hfc : fisherClock 4 t = s-B := by
    rw [fisherClock,←hU,←hR,hB,hS,hβ]
    norm_num [order]
  have hband0 : bandClock 4 0 t = s-B := by simpa [bandClock] using hfc
  have hdrift : Chord.driftWidth 4 t = B := by
    rw [Chord.driftWidth_eq,←hU,←hR,hB,hβ]
    norm_num [order]
  have hbandTop : bandClock 4 ((4:ℝ)/order 4) t = s+β*B := by
    rw [Chord.band_expansion,hfc,htop,hdrift]
    ring
  have hden : 0 < (s-B)*(s+β*B) := by
    have hleft : 0 < s-B := by
      rw [←hband0]
      exact bandClock_pos_of_pos (by omega) (by norm_num) (by norm_num) ht
    have hs0 : 0 < s := by rw [hS]; linarith
    have hright : 0 < s+β*B := by positivity
    exact mul_pos hleft hright
  have hdamp : Chord.damp 4 = 4+2*β := by
    unfold Chord.damp
    rw [hβ]
    norm_num [order]
  have hExpLow : Real.exp (-(4+2*β)*t) = u^2*Real.exp (-2*β*t) := by
    have hu2 : u^2 = Real.exp (-4*t) := by
      calc
        u^2 = Real.exp (-2*t)*Real.exp (-2*t) := by rw [hU]; ring
        _ = Real.exp ((-2*t)+(-2*t)) := by rw [Real.exp_add]
        _ = Real.exp (-4*t) := by congr 1; ring
    have he : Real.exp (-(4+2*β)*t) =
        Real.exp (-4*t)*Real.exp (-2*β*t) := by
      rw [show -(4+2*β)*t=(-4*t)+(-2*β*t) by ring,←Real.exp_add]
    rw [hu2]
    exact he
  have hW : Real.exp (-(Chord.damp 4)*t)-R = β*M := by
    have hexpβ : Real.exp (-4*β*t)=Real.exp (-2*β*t)^2 := by
      calc
        Real.exp (-4*β*t) = Real.exp ((-2*β*t)+(-2*β*t)) := by congr 1; ring
        _ = Real.exp (-2*β*t)*Real.exp (-2*β*t) := by rw [Real.exp_add]
        _ = Real.exp (-2*β*t)^2 := by ring
    rw [hdamp,hExpLow,hRfast,hM,hexpβ]
    field_simp [ne_of_gt hβ0]
  have hdiff : diffusivity μ i-1 = β*(1-T) := by
    rw [diffusivity,hT,hβ]
    norm_num [order]
    ring
  have hmean : Chord.meanWidth μ t i = s+β*M*(1-T) := by
    have hscl : scale t = s := by rw [scale,←hU,hS]
    rw [Chord.meanWidth,Chord.angularWidth,Chord.offset,hscl,←hR,hW,hdiff]
    rw [hβ]
    norm_num [order]
    ring
  have hci : chordInfo μ 0 ((4:ℝ)/order 4) t i =
      (s+(β-1)*B+β*M*(T-1))/((s-B)*(s+β*B)) := by
    unfold chordInfo
    rw [hband0,hbandTop,hmean]
    ring
  have hM0 : 0 ≤ M := by
    rw [hM]
    apply div_nonneg _ hβ0.le
    apply mul_nonneg (by positivity)
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hβ0.le ht.le])
  have hcoef : β*(T-1) ≤ 1 := by
    rw [hβ]
    norm_num [order]
    nlinarith
  have hnum : s+(β-1)*B+β*M*(T-1) ≤ s+β*B-B+M := by
    have hmul := mul_le_mul_of_nonneg_right hcoef hM0
    nlinarith [hmul]
  rw [hci,hL]
  exact div_le_div_of_nonneg_right hnum hden.le

/-- Genuine regularized d=4 source estimate. The cutoff is 37/64, where
the degree-24 Bernstein certificate has a strict margin. -/
theorem d4_actual_slice_cost {ν : Curve 4} (hv : MomentFlow ν) {t : ℝ}
    (ht : 0 < t) (n : ℕ) (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hs : 37/64 ≤ scale t) : sliceCost ν n t ≤ 5/4 := by
  have : NeZero 4 := ⟨by omega⟩
  obtain ⟨x,hxpos,hxlt,hscale,hheat,hthermal,hfisher⟩ := four_clocks ht
  let u := Real.exp (-2*t)
  let s := scale t
  let β := 1/order 4
  let R := thermalFactor 4 t
  let B := (u-R)/(1+2*β)
  let M := u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β
  let L := (s+β*B-B+M)/((s-B)*(s+β*B))
  let T : Fin 4 → ℝ := sourceTemperature ν n
  let I : Fin 4 → ℝ := fun i => info (flowLog ν (regR n) (regS n) t) i
  have hx0 : 0 ≤ x := hxpos.le
  have hx3 : x^3 = Real.exp (-2*t) := by
    rw [scale] at hscale
    linarith
  have hx1 : x ≤ 3/4 := by
    have hs' := hs
    rw [hscale] at hs'
    have hx3le : x^3 ≤ (3/4)^3 := by
      norm_num at hs' ⊢
      linarith
    by_contra hn
    have hgt : 3/4 < x := lt_of_not_ge hn
    have hfactor : 0 < x^2+(3/4)*x+(3/4)^2 := by positivity
    have hprod : 0 < (x-3/4)*(x^2+(3/4)*x+(3/4)^2) :=
      mul_pos (by linarith) hfactor
    have hid : x^3-(3/4)^3 =
        (x-3/4)*(x^2+(3/4)*x+(3/4)^2) := by ring
    nlinarith [hid]
  have hUx : u=x^3 := by dsimp [u]; rw [←hx3]
  have hU : u=Real.exp (-2*t) := rfl
  have hS : s=1-u := by dsimp [s,u,scale]
  have hsx : s=sval x := by dsimp [s,sval]; exact hscale
  have hscale' : scale t=sval x := by dsimp [sval]; exact hscale
  have hβ : β=1/order 4 := rfl
  have hβval : β=1/3 := by norm_num [β,order]
  have hR : R=thermalFactor 4 t := rfl
  have hRx : R=x^8 := by simpa [R] using hthermal
  have hB : B=(u-R)/(1+2*β) := rfl
  have hBval : B=bval x := by
    rw [hB,hUx,hRx,hβval]
    unfold bval
    norm_num
    field_simp
  have hy3 : Real.exp (-2*t/3)^3=Real.exp (-2*t) := by
    rw [←Real.exp_natCast_mul]
    congr 1
    ring
  have hpoweq : Real.exp (-2*t/3)^3=x^3 := by rw [hy3,hx3]
  have hfac : (Real.exp (-2*t/3)-x)*
      (Real.exp (-2*t/3)^2+Real.exp (-2*t/3)*x+x^2)=0 := by nlinarith [hpoweq]
  have hexproot : Real.exp (-2*t/3)=x := by
    rcases mul_eq_zero.mp hfac with h|h
    · linarith
    · have : 0 < Real.exp (-2*t/3)^2+Real.exp (-2*t/3)*x+x^2 := by positivity
      linarith
  have hexpβ : Real.exp (-2*β*t)=x := by
    rw [hβval]
    have he : Real.exp (-2*(1/3)*t)=Real.exp (-2*t/3) := by congr 1; ring
    rw [he]
    exact hexproot
  have hM : M=u^2*Real.exp (-2*β*t)*(1-Real.exp (-2*β*t))/β := rfl
  have hMval : M=mval x := by
    rw [hM,hUx,hexpβ,hβval]
    unfold mval
    ring
  have hL : L=(s+β*B-B+M)/((s-B)*(s+β*B)) := rfl
  have hLval : L=lval x := by
    rw [hL,hsx,hBval,hMval,hβval]
    unfold lval den
    ring
  have hvreg : MomentFlow (regularPath ν n) := regularPath_flow hv n
  let μ := regularPath ν n 0
  have hμ : Standard μ := by dsimp [μ]; exact hvreg.normal 0 le_rfl
  have hδ : MinDiffusion μ 0 :=
    ⟨le_rfl,by norm_num,fun i => (hμ.diffusivity_nonneg (by omega) i)⟩
  obtain ⟨hlo,hhi,hmax⟩ := chord_top (by omega) hμ hδ
  have hcap := chord_measure_test hvreg (μ:=μ) rfl hδ hlo hhi hmax ht
  have hTeq (i : Fin 4) : diagonal μ i = T i := by
    dsimp [μ,T]
    exact regularPath_temp hv n i
  have hTle (i : Fin 4) : T i ≤ 4 := by
    rw [←hTeq i]
    exact hμ.second_bound i
  obtain ⟨hT0,hTsum,hIlower,_⟩ := physical_signed_source (by omega) hv ht.le n hr
  have hI (i : Fin 4) : 1/(aval x+(1-aval x)*T i) ≤ I i := by
    have heq : aval x+(1-aval x)*T i=1-R+R*T i := by
      rw [aval,hRx]
      ring
    rw [heq]
    simpa [I,T,R,thermalFactor] using hIlower i
  have hI' (i : Fin 4) : I i ≤ lval x := by
    have hc : chordInfo μ 0 ((4:ℝ)/order 4) t i ≤ L :=
      d4_actual_chord_bound ht hU hS hβ hR hB hM hL (hTeq i) (hTle i)
    have hp : Prepared (flowLog ν (regR n) (regS n) t) :=
      ⟨hr.smooth,hr.velocity,hr.score,hr.hess,hr.spin,hr.grad⟩
    have heq : law (flowLog ν (regR n) (regS n) t)=regularPath ν n t := by
      change law (logMix (ν t) (regR n) (regS n)) =
        densityMeasure (mix (ν t) (regR n) (regS n))
      exact (hv.normal t ht.le).measure_mix (regR n) (rescaling_reg n).2.1 |>.symm
    have : IsProbabilityMeasure (ν t) := (hv.normal t ht.le).prob
    have : IsProbabilityMeasure (law (flowLog ν (regR n) (regS n) t)) :=
      prob_logMix (μ := ν t) (r := regR n) (s := regS n) (rescaling_reg n).2.1
    have hinfo := compact_score_test_bound hp i _ (fun φ hφ hc => by
      rw [heq]
      exact hcap i φ hφ hc)
    rw [←hLval]
    exact hinfo.trans hc
  have hsourceBound := d4_source_bound hx0 hx1 T I hT0 hTsum hI hI'
  have hthermal' : thermalFactor 4 t*Real.exp (2*t)^2=x^2 := by
    have hcancel : x^3*Real.exp (2*t)=1 := by
      rw [hx3,←Real.exp_add]
      norm_num
    calc
      thermalFactor 4 t*Real.exp (2*t)^2 = x^8*Real.exp (2*t)^2 := by rw [hthermal]
      _ = x^2*(x^3*Real.exp (2*t))^2 := by ring
      _ = x^2 := by rw [hcancel]; ring
  have hAxis (i : Fin 4) :
      loadAxis ν n t i=(4/3)*x^2*(scale t)^2*I i := by
    unfold loadAxis
    rw [hthermal']
    norm_num [order]
    simp [I]
  have hload := signed_load hv ht n hr
  have hloadEq : (∑ i, (3*T i-5/2)*loadAxis ν n t i) =
      3*((4/9)*x^2*(scale t)^2*(∑ i, (3*T i-5/2)*I i)) := by
    calc
      (∑ i, (3*T i-5/2)*loadAxis ν n t i) =
          ∑ i, ((4/3)*x^2*(scale t)^2)*((3*T i-5/2)*I i) := by
            apply Finset.sum_congr rfl
            intro i hi
            rw [hAxis i]
            ring
      _=((4/3)*x^2*(scale t)^2)*(∑ i, (3*T i-5/2)*I i) := by rw [Finset.mul_sum]
      _=3*((4/9)*x^2*(scale t)^2*(∑ i, (3*T i-5/2)*I i)) := by ring
  have hcost : sliceCost ν n t ≤ (4/9)*x^2*(scale t)^2*
      (∑ i, (3*T i-5/2)*I i) := by
    have hq : 0 < order 4 := by norm_num [order]
    apply le_of_mul_le_mul_left _ hq
    calc
      order 4*sliceCost ν n t ≤ ∑ i, (3*T i-5/2)*loadAxis ν n t i := hload
      _=order 4*((4/9)*x^2*(scale t)^2*(∑ i, (3*T i-5/2)*I i)) := by
        rw [hloadEq]
        norm_num [order]
  have hsourceBound' : (4/9)*x^2*(scale t)^2*
      (∑ i, (3*T i-5/2)*I i) < 5/4 := by
    rw [hscale']
    exact hsourceBound
  exact le_of_lt (lt_of_le_of_lt hcost hsourceBound')

/-- Actual d=4 continuation from the first rational time band with a strict
source margin. -/
theorem d4_actual_continue {ν : Curve 4} (hv : MomentFlow ν) {a b : ℝ}
    (ha : 0<a) (hab : a≤b) (hs : 37/64 ≤ scale a)
    (hi : ScaledD ν a ≤ 5) : ScaledD ν b ≤ 5 := by
  have hi' : ScaledD ν a ≤ (4:ℝ)+1 := by nlinarith [hi]
  have hcont : ScaledD ν b ≤ (4:ℝ)+1 :=
    slice_continue hv ha hab hi' (fun x hx n hr => by
      have hxpos : 0 < x := ha.trans_le hx.1
      have hsx : 37/64 ≤ scale x := hs.trans (scale_order.mpr hx.1)
      have hc : sliceCost ν n x ≤ 5/4 := d4_actual_slice_cost hv hxpos n hr hsx
      norm_num at hc ⊢
      exact hc)
  nlinarith [hcont]

/-- Weak-curve version of the d=4 continuation, with only its endpoint cap. -/
theorem d4_actual_continue_weak {ν : Curve 4} (hw : Weak ν) (hn : Normalized (ν 0))
    {a b : ℝ} (ha : 0<a) (hab : a≤b) (hs : 37/64 ≤ scale a)
    (hi : ScaledD ν a ≤ 5) : ScaledD ν b ≤ 5 := by
  obtain ⟨P,_,hp,hP⟩ := hn.axes
  have hv := P.standard_path zero_lt_one hw hP
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp ha).2] at hi
  rw [ScaledD,← (hw.frame_at (static_estimate hw.dim) hn hp (ha.trans_le hab)).2]
  exact d4_actual_continue hv ha hab hs hi

end FastLateD4
end
end Landau.Sharp
