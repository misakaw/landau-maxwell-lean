module
public import Sharp.FastLate28Actual

@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace FastLateD3

/-- The denominator-cleared polynomial for the d=3 directional source at
`v = exp (-t)`. -/
def poly18 (v : ℝ) : ℝ :=
  16 - (99/2)*v^2 + (135/8)*v^4 + (651/8)*v^6 - 117*v^7 +
  (315/4)*v^8 + 234*v^9 - (1539/4)*v^10 - 117*v^11 +
  (2499/8)*v^12 + 117*v^13 - (1449/8)*v^14 - 234*v^15 +
  216*v^16 + 117*v^17 - 106*v^18

def bernNums : List ℕ :=
  [35687235584000000000000000000000000000000000000,
   35687235584000000000000000000000000000000000000,
   35286720166297600000000000000000000000000000000,
   34485689330892800000000000000000000000000000000,
   33287932215337479680000000000000000000000000000,
   31701027094735398400000000000000000000000000000,
   29738013049643777061568000000000000000000000000,
   27419688779061828261344640000000000000000000000,
   24776874957822951800813088000000000000000000000,
   21853116387326187319402651673600000000000000000,
   18709166021554116205516329824480000000000000000,
   15429830054507794190251703106020400000000000000,
   12130782317629045159327905142885563000000000000,
   8959733842185346530727006083642682820000000000,
   6087643817492303545091494753332643377195000000,
   3688002598266623402926975778379511414819500000,
   1882202936041056768486977662821745517040480000,
   688043062917348191228315162139477751717776450,
   18232211668968425143127355214040001107574399]

def bernDen : ℝ := 2230452224000000000000000000000000000000000000

def bernAux : List ℕ → ℕ → ℕ → ℝ → ℝ
  | [], _, _, _ => 0
  | c::cs, n, i, y =>
      (c:ℝ)/bernDen * (Nat.choose n i : ℝ) * y^i * (1-y)^(n-i) +
        bernAux cs n (i+1) y

def bernEval (y : ℝ) : ℝ :=
  bernAux bernNums 18 0 y

theorem bern_identity (y : ℝ) : poly18 ((149/200)*y) = bernEval y := by
  norm_num [poly18,bernEval,bernAux,bernNums,bernDen,Nat.choose]
  ring

theorem bernAux_nonneg (cs : List ℕ) (n i : ℕ) (y : ℝ)
    (hidx : i+cs.length ≤ n+1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ bernAux cs n i y := by
  induction cs generalizing i with
  | nil => simp [bernAux]
  | cons c cs ih =>
    simp only [List.length_cons] at hidx
    have hnext : i+1+cs.length ≤ n+1 := by omega
    have hy' : 0 ≤ 1-y := by linarith
    simp only [bernAux]
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num [bernDen]))
        (Nat.cast_nonneg _)) (pow_nonneg hy0 _)) (pow_nonneg hy' _)
    · exact ih (i+1) hnext

theorem bern_positive {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : 0 < bernEval y := by
  by_cases hyz : y = 0
  · subst y
    norm_num [bernEval,bernAux,bernNums,bernDen,Nat.choose]
  by_cases hyone : y = 1
  · subst y
    norm_num [bernEval,bernAux,bernNums,bernDen,Nat.choose]
  have hy0' : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hyz)
  have hne : 1-y ≠ 0 := by
    intro heq
    apply hyone
    linarith
  have hy1' : 0 < 1-y := lt_of_le_of_ne (by linarith) (Ne.symm hne)
  have htail : 0 ≤ bernAux bernNums.tail 18 1 y := by
    apply bernAux_nonneg
    · simp [bernNums]
    · exact hy0
    · exact hy1
  change 0 < bernAux bernNums 18 0 y
  rw [bernNums,bernAux]
  norm_num [Nat.choose]
  have hhead : 0 < ((35687235584000000000000000000000000000000000000:ℝ) /
      bernDen) * (1-y)^18 := by
    exact mul_pos (div_pos (by norm_num) (by norm_num [bernDen]))
      (pow_pos hy1' _)
  exact add_pos_of_pos_of_nonneg (by simpa [bernDen] using hhead) htail

theorem poly18_pos {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 149/200) : 0 < poly18 v := by
  let y := (200/149)*v
  have hy0 : 0 ≤ y := by dsimp [y]; positivity
  have hy1 : y ≤ 1 := by
    dsimp [y]
    calc
      (200/149)*v ≤ (200/149)*(149/200) :=
        mul_le_mul_of_nonneg_left hv1 (by norm_num)
      _ = 1 := by norm_num
  have hv : v = (149/200)*y := by
    dsimp [y]
    calc
      v = 1*v := by ring
      _ = ((149:ℝ)/200*(200/149))*v := by norm_num
      _ = (149/200)*(200/149*v) := by ring
  rw [hv,bern_identity]
  exact bern_positive hy0 hy1

def d3S (v : ℝ) := 1-v^2
def d3A (v : ℝ) := 1-v^6
def d3B (v : ℝ) := (v^2-v^6)/2
def d3M (v : ℝ) := 2*v^5*(1-v)
def d3Den (v : ℝ) := (d3S v-d3B v)*(d3S v+d3B v/2)
def d3L (v : ℝ) := (d3S v-d3B v/2+d3M v)/d3Den v
def d3K (v : ℝ) := (3/4)*v^2*(d3S v)^2*((13/2)*d3L v-5/d3A v)

private theorem d3_exp_power (t : ℝ) (n : ℕ) :
    Real.exp (-t)^n = Real.exp (-(n:ℝ)*t) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, ← Real.exp_add]
      congr 1
      push_cast
      ring

/-- The exact d=3 scalar source has a strict `4/3` margin through the
explicit 18th degree Bernstein certificate above. -/
theorem d3_scalar_certificate {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 149/200) :
    d3K v < 4/3 := by
  have hv3 : v ≤ 3/4 := le_trans hv1 (by norm_num)
  have hu : v^2 ≤ 9/16 := by nlinarith [mul_le_mul_of_nonneg_left hv3 hv0]
  have hu0 : 0 ≤ v^2 := sq_nonneg v
  have hu1 : v^2 ≤ 1 := by nlinarith
  have hpow : v^6 ≤ (9/16)^3 := by
    have h := pow_le_pow_left₀ hu0 hu 3
    nlinarith
  have hpowle : v^6 ≤ v^2 := by
    have h := mul_nonneg (sq_nonneg (v^2)) (sub_nonneg.mpr hu1)
    nlinarith
  have hs : 0 < d3S v := by dsimp [d3S]; nlinarith
  have hA : 0 < d3A v := by
    dsimp [d3A]
    nlinarith [hpow]
  have hA1 : d3A v ≤ 1 := by
    dsimp [d3A]
    nlinarith [pow_nonneg hv0 6]
  have hB0 : 0 ≤ d3B v := by
    dsimp [d3B]
    nlinarith [hpowle]
  have hB1 : d3B v ≤ 9/32 := by
    dsimp [d3B]
    nlinarith [pow_nonneg hv0 6,hu]
  have hleft : 0 < d3S v-d3B v := by
    dsimp [d3S]
    nlinarith [hu,hB1]
  have hright : 0 < d3S v+d3B v/2 := by
    exact add_pos_of_pos_of_nonneg hs (by positivity)
  have hD : 0 < d3Den v := by
    unfold d3Den
    exact mul_pos hleft hright
  have hM : 0 ≤ d3M v := by
    unfold d3M
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by linarith)
  have hsid : poly18 v = 16*d3Den v*d3A v - 9*v^2*(d3S v)^2*
      ((13/2)*(d3S v-d3B v/2+d3M v)*d3A v - 5*d3Den v) := by
    unfold poly18 d3Den d3A d3S d3B d3M
    ring
  have hp := poly18_pos hv0 hv1
  have hK : d3K v =
      (3*v^2*(d3S v)^2*((13/2)*(d3S v-d3B v/2+d3M v)*d3A v-
        5*d3Den v))/(4*d3Den v*d3A v) := by
    unfold d3K d3L
    field_simp [ne_of_gt hD,ne_of_gt hA]
  rw [hK]
  apply (div_lt_iff₀ (by positivity : 0 < 4*d3Den v*d3A v)).2
  nlinarith [hsid,hp]

def d3Slope (A L : ℝ) := (13/6)*L+5/(6*A)

/-- Denominator and chord controls for the actual three-dimensional chord. -/
theorem d3_chord_constants {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 149/200) :
    0 < d3A v ∧ d3A v ≤ 1 ∧ 0 < d3S v ∧ d3S v ≤ d3A v ∧
      0 < d3Den v ∧ 1/d3S v ≤ d3L v ∧
      3*d3A v+5/2*(1-d3A v) ≤ d3Slope (d3A v) (d3L v)*(d3A v)^2 := by
  have hv3 : v ≤ 3/4 := le_trans hv1 (by norm_num)
  have hu0 : 0 ≤ v^2 := sq_nonneg v
  have hu1 : v^2 ≤ 9/16 := by nlinarith [mul_le_mul_of_nonneg_left hv3 hv0]
  have hs : 0 < d3S v := by unfold d3S; nlinarith
  have hA : 0 < d3A v := by
    unfold d3A
    have hp : v^6 ≤ (9/16)^3 := by
      have h := pow_le_pow_left₀ hu0 hu1 3
      nlinarith
    nlinarith
  have hA1 : d3A v ≤ 1 := by unfold d3A; nlinarith [pow_nonneg hv0 6]
  have hAlo : d3S v ≤ d3A v := by
    unfold d3S d3A
    have hv4 : v^4 ≤ 1 := by
      have h := pow_le_pow_left₀ hv0 (by nlinarith [hv3] : v ≤ 1) 4
      nlinarith
    have hp : v^6 ≤ v^2 := by
      have h := mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv4)
      nlinarith
    nlinarith
  have hB0 : 0 ≤ d3B v := by
    unfold d3B
    have hv4 : v^4 ≤ 1 := by
      have h := pow_le_pow_left₀ hv0 (by nlinarith [hv3] : v ≤ 1) 4
      nlinarith
    have hp : v^6 ≤ v^2 := by
      have h := mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv4)
      nlinarith
    nlinarith
  have hB1 : d3B v < d3S v := by
    unfold d3B d3S
    nlinarith [hu1, pow_nonneg hv0 6]
  have hleft : 0 < d3S v-d3B v := sub_pos.mpr hB1
  have hright : 0 < d3S v+d3B v/2 := add_pos_of_pos_of_nonneg hs (by positivity)
  have hD : 0 < d3Den v := by unfold d3Den; exact mul_pos hleft hright
  have hM0 : 0 ≤ d3M v := by
    unfold d3M
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by nlinarith [hv3])
  have hL : 1/d3S v ≤ d3L v := by
    unfold d3L
    rw [div_le_div_iff₀ hs hD]
    have heq : d3S v*(d3S v-d3B v/2+d3M v)-d3Den v =
        d3S v*d3M v+(d3B v)^2/2 := by unfold d3Den; ring
    nlinarith [heq,hM0,sq_nonneg (d3B v)]
  have hpoly : 0 ≤ 13*(d3A v)^2+2*d3A v*d3S v-15*d3S v := by
    have heq : 13*(d3A v)^2+2*d3A v*d3S v-15*d3S v =
        v^2*(13-28*(v^2)^2)+2*(v^2)^4+13*(v^2)^6 := by
      unfold d3A d3S
      ring
    have hfactor : 0 ≤ 13-28*(v^2)^2 := by nlinarith [sq_nonneg (v^2), hu1]
    rw [heq]
    positivity
  have hlow : (13/6)*(d3A v)^2/d3S v+(5/6)*d3A v ≤
      d3Slope (d3A v) (d3L v)*(d3A v)^2 := by
    have hmul := mul_le_mul_of_nonneg_right hL (show 0 ≤ (13/6)*(d3A v)^2 by positivity)
    calc
      (13/6)*(d3A v)^2/d3S v+(5/6)*d3A v =
          (1/d3S v)*((13/6)*(d3A v)^2)+(5/(6*d3A v))*(d3A v)^2 := by
            field_simp [ne_of_gt hs,ne_of_gt hA]
      _ ≤ d3L v*((13/6)*(d3A v)^2)+(5/(6*d3A v))*(d3A v)^2 := by
            exact add_le_add hmul le_rfl
      _ = d3Slope (d3A v) (d3L v)*(d3A v)^2 := by unfold d3Slope; ring
  have hgap : (3*d3A v+5/2*(1-d3A v)) ≤
      (13/6)*(d3A v)^2/d3S v+(5/6)*d3A v := by
    have heq : (13/6)*(d3A v)^2/d3S v+(5/6)*d3A v-
        (3*d3A v+5/2*(1-d3A v)) =
        (13*(d3A v)^2+2*d3A v*d3S v-15*d3S v)/(6*d3S v) := by
      field_simp [ne_of_gt hs]
      ring
    rw [← sub_nonneg, heq]
    exact div_nonneg hpoly (by positivity)
  exact ⟨hA,hA1,hs,hAlo,hD,hL,hgap.trans hlow⟩

/-- The actual regularized Fisher information is bounded by the explicit
three-dimensional chord used by the scalar certificate. -/
private theorem d3_actual_chord_bound {μ : Measure (Space 3)} {i : Fin 3}
    {t v u s R B M L T : ℝ} (ht : 0 < t) (hv : v = Real.exp (-t))
    (hU : u = Real.exp (-2*t)) (hS : s = 1-u)
    (hR : R = thermalFactor 3 t) (hB : B = (u-R)/2)
    (hM : M = 2*v^5*(1-v))
    (hL : L = (s-B/2+M)/((s-B)*(s+B/2)))
    (hT : diagonal μ i = T) (hTle : T ≤ 3) :
    chordInfo μ 0 ((3:ℝ)/order 3) t i ≤ L := by
  have huv : u = v^2 := by
    calc
      u = Real.exp (-2*t) := hU
      _ = Real.exp (-t)^2 := (d3_exp_power t 2).symm
      _ = v^2 := by rw [← hv]
  have hRv : R = v^6 := by
    have hrate : relaxationRate 3 = 6 := by norm_num [relaxationRate,order]
    calc
      R = thermalFactor 3 t := hR
      _ = Real.exp (-(6:ℝ)*t) := by rw [thermalFactor,hrate]
      _ = Real.exp (-t)^6 := (d3_exp_power t 6).symm
      _ = v^6 := by rw [← hv]
  have hqβ : (order 3)*(1/order 3) = 1 := by norm_num [order]
  have hfc : fisherClock 3 t = s-B := by
    rw [fisherClock,←hU,←hR,←hS]
    norm_num [order]
    rw [←hB]
  have hband0 : bandClock 3 0 t = s-B := by simpa [bandClock] using hfc
  have hdrift : Chord.driftWidth 3 t = B := by
    rw [Chord.driftWidth_eq,←hU,←hR]
    norm_num [order]
    rw [←hB]
  have htop : (3:ℝ)/order 3 = 1+1/2 := by norm_num [order]
  have hbandTop : bandClock 3 ((3:ℝ)/order 3) t = s+B/2 := by
    rw [Chord.band_expansion,hfc,htop,hdrift]
    ring
  have hscl : scale t=s := by
    unfold scale
    rw [←hU,hS]
  have hs0 : 0 < s := by rw [← hscl]; exact (scale_range ht).1
  have hleft : 0 < s-B := by
    rw [← hband0]
    exact bandClock_pos_of_pos (by omega) (by norm_num) (by norm_num) ht
  have hB0 : 0 ≤ B := by
    rw [hB,huv,hRv]
    have hv0 : 0 ≤ v := by rw [hv]; exact (Real.exp_pos _).le
    have hv1 : v ≤ 1 := by rw [hv]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hv4 : v^4 ≤ 1 := by
      calc
        v^4 ≤ 1^4 := pow_le_pow_left₀ hv0 hv1 4
        _ = 1 := by norm_num
    have hpow : v^6 ≤ v^2 := by
      have h := mul_nonneg (sq_nonneg v) (sub_nonneg.mpr hv4)
      nlinarith
    nlinarith
  have hright : 0 < s+B/2 := by linarith [hs0,hB0]
  have hden : 0 < (s-B)*(s+B/2) := mul_pos hleft hright
  have hdamp : Chord.damp 3 = 5 := by norm_num [Chord.damp,order]
  have hexp5 : Real.exp (-(Chord.damp 3)*t) = v^5 := by
    calc
      Real.exp (-(Chord.damp 3)*t) = Real.exp (-(5:ℝ)*t) := by rw [hdamp]
      _ = Real.exp (-t)^5 := (d3_exp_power t 5).symm
      _ = v^5 := by rw [← hv]
  have hW : Real.exp (-(Chord.damp 3)*t)-R = (1/order 3)*M := by
    rw [hexp5,hRv,hM]
    norm_num [order]
    ring
  have hdiff : diffusivity μ i-1=(1/order 3)*(1-T) := by
    have hq : order 3=2 := by norm_num [order]
    rw [diffusivity,hT,hq]
    ring
  have hmean : Chord.meanWidth μ t i=s+(1/order 3)*M*(1-T) := by
    rw [Chord.meanWidth,Chord.angularWidth,Chord.offset,hscl,←hR,hW,hdiff]
    norm_num [order]
    ring
  have hci : chordInfo μ 0 ((3:ℝ)/order 3) t i =
      (s-B/2+(1/order 3)*M*(T-1))/((s-B)*(s+B/2)) := by
    unfold chordInfo
    rw [hband0,hbandTop,hmean]
    norm_num [order]
    ring
  have hM0 : 0 ≤ M := by
    rw [hM]
    have hv0 : 0 ≤ v := by rw [hv]; exact (Real.exp_pos _).le
    have hv1 : v ≤ 1 := by rw [hv]; exact Real.exp_le_one_iff.mpr (by linarith)
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (sub_nonneg.mpr hv1)
  have hcoef : (1/order 3)*(T-1) ≤ 1 := by
    have hq : order 3=2 := by norm_num [order]
    rw [hq]
    nlinarith [hTle]
  have hnum : s-B/2+(1/order 3)*M*(T-1) ≤ s-B/2+M := by
    have hmul := mul_le_mul_of_nonneg_right hcoef hM0
    nlinarith [hmul]
  rw [hci,hL]
  apply (div_le_div_iff₀ hden hden).2
  exact mul_le_mul_of_nonneg_right hnum hden.le

/- End actual chord bridge. -/

/-- Chord interpolation for the three-dimensional temperature interval. -/
theorem d3_chord_point {A L y I : ℝ} (hA : 0 < A) (hA1 : A ≤ 1)
    (hL : 1/A ≤ L) (hy0 : 0 ≤ y) (hy3 : y ≤ 3)
    (hI : 1/(A+(1-A)*y) ≤ I) (hI' : I ≤ L)
    (hlin : 3*A+5/2*(1-A) ≤ d3Slope A L*A^2) :
    (3*y-5/2)*I ≤ d3Slope A L*y-5/(2*A) := by
  have hden : 0 < A+(1-A)*y :=
    add_pos_of_pos_of_nonneg hA (mul_nonneg (sub_nonneg.mpr hA1) hy0)
  by_cases hs : 0 ≤ 3*y-5/2
  · have hprod : 0 ≤ (5/2)*(1-y/3)*(L-1/A) :=
      mul_nonneg (mul_nonneg (by norm_num) (by nlinarith)) (sub_nonneg.mpr hL)
    have hgap : (3*y-5/2)*L ≤ d3Slope A L*y-5/(2*A) := by
      have heq : d3Slope A L*y-5/(2*A)-(3*y-5/2)*L =
          (5/2)*(1-y/3)*(L-1/A) := by unfold d3Slope; ring
      linarith [heq, hprod]
    exact (mul_le_mul_of_nonneg_left hI' hs).trans hgap
  · have hs' : 3*y-5/2 ≤ 0 := le_of_not_ge hs
    have hfirst := mul_le_mul_of_nonpos_left hI hs'
    have hslope : 0 ≤ d3Slope A L := by
      have hbase : 0 < 3*A+5/2*(1-A) := by nlinarith [hA,hA1]
      by_contra hn
      have hn' : d3Slope A L < 0 := lt_of_not_ge hn
      nlinarith [hlin]
    have hnum : 0 ≤ y*(d3Slope A L*A^2-(3*A+5/2*(1-A))) +
        d3Slope A L*A*(1-A)*y^2 := by
      apply add_nonneg
      · exact mul_nonneg hy0 (sub_nonneg.mpr hlin)
      · positivity
    have hgap : (3*y-5/2)*(1/(A+(1-A)*y)) ≤
        d3Slope A L*y-5/(2*A) := by
      have heq : d3Slope A L*y-5/(2*A)-(3*y-5/2)*(1/(A+(1-A)*y)) =
          (y*(d3Slope A L*A^2-(3*A+5/2*(1-A)))+
            d3Slope A L*A*(1-A)*y^2)/(A*(A+(1-A)*y)) := by
        field_simp [ne_of_gt hA,ne_of_gt hden]
        ring
      have hgap' : 0 ≤ d3Slope A L*y-5/(2*A)-
          (3*y-5/2)*(1/(A+(1-A)*y)) := by
        rw [heq]
        exact div_nonneg hnum (by positivity)
      linarith
    exact hfirst.trans hgap

/-- Summing the single-coordinate chord bound and then applying the exact
Bernstein scalar certificate gives the strict d=3 source margin. -/
theorem d3_source_bound {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 149/200)
    (T I : Fin 3 → ℝ) (hT : ∀ i, 0 ≤ T i) (hTsum : ∑ i, T i = 3)
    (hI : ∀ i, 1/(d3A v+(1-d3A v)*T i) ≤ I i)
    (hI' : ∀ i, I i ≤ d3L v)
    (hL : 1/d3A v ≤ d3L v)
    (hlin : 3*d3A v+5/2*(1-d3A v) ≤ d3Slope (d3A v) (d3L v)*(d3A v)^2) :
    (3/4)*v^2*(d3S v)^2*(∑ i, (3*T i-5/2)*I i) < 4/3 := by
  have hTle (i : Fin 3) : T i ≤ 3 := by
    have h := Finset.single_le_sum (f := T) (fun j _ => hT j) (Finset.mem_univ i)
    rw [hTsum] at h
    exact h
  have hA : 0 < d3A v := by
    dsimp [d3A]
    have hp : v^6 ≤ (9/16)^3 := by
      have h := pow_le_pow_left₀ (sq_nonneg v) (by nlinarith [mul_le_mul_of_nonneg_left hv1 hv0] : v^2 ≤ 9/16) 3
      nlinarith
    nlinarith
  have hA1 : d3A v ≤ 1 := by
    unfold d3A
    nlinarith [sq_nonneg v, pow_nonneg hv0 6]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    d3_chord_point (A := d3A v) (L := d3L v) (y := T i) (I := I i)
      hA hA1 hL (hT i) (hTle i) (hI i) (hI' i) hlin)
  have hsum' : (∑ i, (3*T i-5/2)*I i) ≤ (13/2)*d3L v-5/d3A v := by
    calc
      (∑ i, (3*T i-5/2)*I i) ≤ ∑ i, (d3Slope (d3A v) (d3L v)*T i-5/(2*d3A v)) := hsum
      _ = d3Slope (d3A v) (d3L v)*3-3*(5/(2*d3A v)) := by
        rw [Finset.sum_sub_distrib,←Finset.mul_sum,hTsum]
        simp
      _ = (13/2)*d3L v-5/d3A v := by unfold d3Slope; ring
  have hfactor : 0 ≤ (3/4)*v^2*(d3S v)^2 := by positivity
  have hscalar := d3_scalar_certificate hv0 hv1
  calc
    (3/4)*v^2*(d3S v)^2*(∑ i, (3*T i-5/2)*I i) ≤
        (3/4)*v^2*(d3S v)^2*((13/2)*d3L v-5/d3A v) :=
      mul_le_mul_of_nonneg_left hsum' hfactor
    _ = d3K v := by unfold d3K; ring
    _ < 4/3 := hscalar

end FastLateD3
end
end Landau.Sharp
