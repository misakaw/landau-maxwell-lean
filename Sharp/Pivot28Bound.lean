module
public import Sharp.Pivot28Data
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular
namespace Prompt.Pivot
open Delta
variable {μ₀ : Measure (Space 3)} {t : ℝ}

private theorem exp_integer_power (t : ℝ) (u : ℝ) (hu : u = Real.exp (-t)) (n : ℕ) :
    Real.exp (-(n : ℝ) * t) = u ^ n := by
  induction n with
  | zero => simp [hu]
  | succ n ih =>
      rw [show -((n + 1 : ℕ) : ℝ) * t = -(n : ℝ) * t + -t by push_cast; ring,
        Real.exp_add, ih, hu, pow_succ]

private theorem row_identity (D h V B β S J I : ℝ)
    (hV : V ≠ 0) (hS : S ≠ 0) :
    2 * (D/V) + (J - ((D+h)^2/V + β^2*B))/S +
      (S-2*h)*(I-1/V) =
    (J-β^2*B-(D+h-S)^2/V)/S + (S-2*h)*I := by
  field_simp [hV, hS]
  ring

private theorem two_square_jensen (a b v w u : ℝ)
    (hv : 0 < v) (hw : 0 < w) (hu : 0 < u) :
    (a^2/(u*v) + b^2/(u*w)) ≥ (a+b)^2/(u*(v+w)) := by
  have hvw : 0 < v*w*(v+w) := by positivity
  have hd : u*v*w*(v+w) ≠ 0 := by positivity
  have hnon : 0 ≤ (a*w-b*v)^2/(u*v*w*(v+w)) := by
    exact div_nonneg (sq_nonneg _) (by positivity)
  have heq : a^2/(u*v) + b^2/(u*w) - (a+b)^2/(u*(v+w)) =
      (a*w-b*v)^2/(u*v*w*(v+w)) := by
    field_simp [ne_of_gt hu, ne_of_gt hv, ne_of_gt hw, ne_of_gt (by positivity : 0 < v+w)]
    ring
  linarith

theorem amount_bound (hn : Standard μ₀) (ht : 0 < t) (k : Fin 3) (κ P Q : ℝ)
    {W U : ℝ} (hw : 0 < W) (hu : 0 < U) :
    Delta.price μ₀ k t (Axial.timeX t)
      (heat (Axial.timeX t) (diffusivity μ₀ k)) κ
      (weights k W U) (invoice μ₀ k t κ P Q) 0
      (fun m => chordInfo μ₀ (diffusivity μ₀ k) (((3:ℕ):ℝ)/order 3) t m) ≤
      amount (Axial.timeX t) (diffusivity μ₀ k) κ P Q W U := by
  classical
  let x := Axial.timeX t
  let δ := diffusivity μ₀ k
  let h := heat x δ
  let u₀ := Real.exp (-t)
  obtain ⟨i,j,hi,hj,hij⟩ := Early.pair k
  have htrace : diagonal μ₀ k + diagonal μ₀ i + diagonal μ₀ j = 3 := by
    have hs := hn.trace
    rw [Early.triple hi hj hij] at hs
    exact hs
  have hδ : δ = (3-diagonal μ₀ k)/2 := by
    dsimp [δ, diffusivity]
    norm_num [order]
  have hTk : diagonal μ₀ k = 3-2*δ := by linarith
  have hTij : diagonal μ₀ i + diagonal μ₀ j = 2*δ := by linarith
  have hDij : diffusivity μ₀ i + diffusivity μ₀ j = 3-δ := by
    dsimp [diffusivity]
    norm_num [order]
    linarith
  have hu0 : u₀ = Real.exp (-t) := rfl
  have hx : x = 1-u₀ := by dsimp [x, Axial.timeX, u₀]
  have hxy : y x = u₀ := by
    dsimp [x, Axial.timeX, y, u₀]
    ring
  have hE (n : ℕ) : Real.exp (-(n:ℝ)*t) = u₀^n :=
    exp_integer_power t u₀ hu0 n
  have hE2 : Real.exp (-2*t) = u₀^2 := by
    convert hE 2 using 1
  have hE4 : Real.exp (-4*t) = u₀^4 := by
    convert hE 4 using 1
  have hE5 : Real.exp (-5*t) = u₀^5 := by
    convert hE 5 using 1
  have hE6 : Real.exp (-6*t) = u₀^6 := by
    convert hE 6 using 1
  have hbeta : (((3:ℕ):ℝ)/order 3) = (3:ℝ)/2 := by norm_num [order]
  have hthermal : thermalFactor 3 t = u₀^6 := by
    rw [thermalFactor, show relaxationRate 3 = 6 by norm_num [relaxationRate, order], hE6]
  have hscale : Landau.Sharp.scale t = unit x := by
    rw [Landau.Sharp.scale, hE2]
    unfold unit
    rw [hxy]
  have hang : Chord.angularWidth 3 t = ang x := by
    rw [Chord.angularWidth, show Chord.damp 3 = 5 by norm_num [Chord.damp, order],
      hE5, hthermal]
    unfold ang y
    rw [hx]
    norm_num [order]
    ring_nf
  have hlow : bandClock 3 δ t = lower x δ := by
    rw [bandClock]
    unfold fisherClock
    rw [hthermal, hE2, hx]
    unfold lower unit width y
    norm_num [order]
    ring
  have hhigh : bandClock 3 (((3:ℕ):ℝ)/order 3) t = higher x := by
    rw [hbeta]
    rw [bandClock]
    unfold fisherClock
    rw [hthermal, hE2, hx]
    unfold higher unit width y
    norm_num [order]
    ring
  have hVhot : clockVar μ₀ t k = VH x δ := by
    simp only [clockVar, clockTemp]
    rw [hthermal, hE2, hTk]
    unfold VH z R BH y
    rw [hx]
    ring
  have hBhot : meanSq μ₀ t k = BH x δ := by
    simp only [meanSq]
    rw [hE2, hTk]
    unfold BH y
    rw [hx]
    ring
  have hhalfHot : clockVarHalf μ₀ t k =
      3*u₀^6*(1-diagonal μ₀ k)+2*u₀^4*diagonal μ₀ k := by
    unfold clockVarHalf clockTemp thermalFactor
    rw [show relaxationRate 3 = 6 by norm_num [relaxationRate, order], hE6, hE2]
    ring
  have hKhot0 : x*clockVarHalf μ₀ t k+h = AH x δ := by
    dsimp [h]
    unfold AH VH z R BH heat y
    rw [hhalfHot, hTk, hx]
    ring
  have hVcold : clockVar μ₀ t i + clockVar μ₀ t j = 2*VC x δ := by
    simp only [clockVar, clockTemp]
    rw [hthermal, hE2]
    unfold VC z R BC y
    rw [hx]
    have h6 := congrArg (fun v : ℝ => u₀^6*v) hTij
    have h4 := congrArg (fun v : ℝ => u₀^4*v) hTij
    nlinarith [h6, h4]
  have hBcold : meanSq μ₀ t i + meanSq μ₀ t j = 2*BC x δ := by
    simp only [meanSq]
    rw [hE2]
    calc
      _ = u₀^4 * (diagonal μ₀ i + diagonal μ₀ j) := by ring
      _ = 2*u₀^4*δ := by linear_combination u₀^4 * hTij
      _ = 2*BC x δ := by unfold BC y; rw [hx]; ring
  have hhalfCold : clockVarHalf μ₀ t i + clockVarHalf μ₀ t j =
      6*u₀^6*(1-δ)+4*u₀^4*δ := by
    unfold clockVarHalf clockTemp thermalFactor
    rw [show relaxationRate 3 = 6 by norm_num [relaxationRate, order], hE6, hE2]
    have h6 := congrArg (fun v : ℝ => u₀^6*v) hTij
    have h4 := congrArg (fun v : ℝ => u₀^4*v) hTij
    nlinarith [h6, h4]
  have hKcold0 : x*clockVarHalf μ₀ t i+h + (x*clockVarHalf μ₀ t j+h) =
      2*AC x δ := by
    calc
      _ = x*(clockVarHalf μ₀ t i+clockVarHalf μ₀ t j)+2*h := by ring
      _ = 2*AC x δ := by
        dsimp [h]
        unfold AC VC z R BC heat y
        rw [hhalfCold, hx]
        ring
  have hsumAll : (∑ m : Fin 3, diagonal μ₀ m) = 3 := by
    rw [Early.triple hi hj hij]
    exact htrace
  have hsumEx : (∑ m : Fin 3, if m = k then 0 else diagonal μ₀ m) = 2*δ := by
    rw [Early.triple hi hj hij]
    simpa [hi, hj] using hTij
  have havg : avg (fun m : Fin 3 => if m = k then 0 else diagonal μ₀ m) =
      2*δ/3 := by
    unfold avg
    rw [hsumEx]
    norm_num
  have hJpoolHot : Ray.Jpool μ₀ k t k = 2*δ*bh x := by
    rw [Ray.Jpool_axis, havg, show fast 3 = 5 by norm_num [fast, order], hE2, hE5, hx]
    unfold bh y
    ring
  have hJpoolCold : Ray.Jpool μ₀ k t i + Ray.Jpool μ₀ k t j = 2*δ*bc x := by
    rw [Ray.Jpool_transverse μ₀ k i hi t, Ray.Jpool_transverse μ₀ k j hj t,
      havg, show fast 3 = 5 by norm_num [fast, order], hE2, hE5, hx]
    unfold bc y
    have h2 := congrArg (fun v : ℝ => u₀^2*v) hTij
    have h5 := congrArg (fun v : ℝ => u₀^5*v) hTij
    nlinarith
  have hsideK : Ray.side k k = 0 := by simp [Ray.side]
  have hsideI : Ray.side k i = 1 := by simp [Ray.side, hi]
  have hsideJ : Ray.side k j = 1 := by simp [Ray.side, hj]
  have hKhot : x*clockVarHalf μ₀ t k+h+
      κ*(Ray.Jpool μ₀ k t k-Ray.side k k*meanSq μ₀ t k) = axH x δ κ := by
    rw [hJpoolHot, hsideK, hKhot0]
    unfold axH
    ring
  have hKcold :
      (x*clockVarHalf μ₀ t i+h+κ*(Ray.Jpool μ₀ k t i-Ray.side k i*meanSq μ₀ t i)) +
      (x*clockVarHalf μ₀ t j+h+κ*(Ray.Jpool μ₀ k t j-Ray.side k j*meanSq μ₀ t j)) =
      2*axC x δ κ := by
    rw [hsideI, hsideJ]
    unfold axC
    linear_combination hKcold0 + κ*hJpoolCold - κ*hBcold
  have hIchord :
      chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t i +
      chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t j = IC x δ := by
    rw [chordInfo, chordInfo, Chord.meanWidth, Chord.meanWidth,
      Chord.offset, Chord.offset, hlow, hhigh, hscale, hang]
    unfold IC
    have ho : (diffusivity μ₀ i-1)+(diffusivity μ₀ j-1) = 1-δ := by linarith [hDij]
    calc
      _ = (2*(lower x δ+higher x-unit x)-
          ang x*((diffusivity μ₀ i-1)+(diffusivity μ₀ j-1))) /
          (lower x δ*higher x) := by ring
      _ = (2*lower x δ+(width x-ang x)+ang x*δ)/
          (lower x δ*higher x) := by
        rw [ho]
        unfold lower higher unit width y
        ring
  have hIhot : chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t k = IH x δ := by
    rw [chordInfo, Chord.meanWidth, Chord.offset, hlow, hhigh, hscale, hang]
    unfold IH
    simp only [show diffusivity μ₀ k = δ by rfl]
    unfold higher unit width y
    rw [hx]
    ring
  have hvk : 0 < clockVar μ₀ t k := clockVar_pos (by norm_num) hn ht k
  have hvi : 0 < clockVar μ₀ t i := clockVar_pos (by norm_num) hn ht i
  have hvj : 0 < clockVar μ₀ t j := clockVar_pos (by norm_num) hn ht j
  have hrow (m : Fin 3) (hm : m ≠ k) :
      2*Delta.α μ₀ k t x 0 κ m + axis k (1/W) (1/U) m *
        (axis k P (Q/2) m - Delta.floor μ₀ k t x h κ m) +
        (1/axis k (1/W) (1/U) m-2*h) *
          (chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t m-1/clockVar μ₀ t m) =
      (Q/2-(κ-2*x)^2*meanSq μ₀ t m-
        (x*clockVarHalf μ₀ t m+h+
          κ*(Ray.Jpool μ₀ k t m-Ray.side k m*meanSq μ₀ t m)-U)^2/
          clockVar μ₀ t m)/U+
        (U-2*h)*chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t m := by
    have hm' : axis k P (Q/2) m = Q/2 := by simp [axis, hm]
    have hp : axis k (1/W) (1/U) m = 1/U := by simp [axis, hm]
    have hVm : clockVar μ₀ t m ≠ 0 := ne_of_gt (clockVar_pos (by norm_num) hn ht m)
    rw [hm', hp]
    let D := x*clockVarHalf μ₀ t m +
      κ*(Ray.Jpool μ₀ k t m-Ray.side k m*meanSq μ₀ t m)
    have hα : Delta.α μ₀ k t x 0 κ m = D/clockVar μ₀ t m := by
      simp [Delta.α, D]
    have hαh : Delta.α μ₀ k t x h κ m =
        (D+h)/clockVar μ₀ t m := by
      simp [Delta.α, D]
      ring
    have hβ : Delta.β k x κ m = κ-2*x := by
      simp [Delta.β, Ray.side, hm]
      ring
    have hf : Delta.floor μ₀ k t x h κ m =
        (D+h)^2/clockVar μ₀ t m+(κ-2*x)^2*meanSq μ₀ t m := by
      rw [Delta.floor, hαh, hβ]
      field_simp [hVm]
    rw [hα, hf]
    have hS' : U ≠ 0 := ne_of_gt hu
    have hrec : 1/(1/U) = U := by field_simp
    rw [hrec]
    have hrowD := row_identity D h (clockVar μ₀ t m) (meanSq μ₀ t m)
      (κ-2*x) U (Q/2) (chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t m) hVm hS'
    convert hrowD using 1
    field_simp [hS']
    ring
  have hrowHot :
      2*Delta.α μ₀ k t x 0 κ k + axis k (1/W) (1/U) k *
        (axis k P (Q/2) k - Delta.floor μ₀ k t x h κ k) +
        (1/axis k (1/W) (1/U) k-2*h) *
          (chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t k-1/clockVar μ₀ t k) =
      (P-4*x^2*BH x δ-(axH x δ κ-W)^2/VH x δ)/W+(W-2*h)*IH x δ := by
    have hp : axis k P (Q/2) k = P := by simp [axis]
    have hwgt : axis k (1/W) (1/U) k = 1/W := by simp [axis]
    rw [hp, hwgt, ← hVhot, ← hBhot, ← hIhot]
    let D := x*clockVarHalf μ₀ t k+
      κ*(Ray.Jpool μ₀ k t k-Ray.side k k*meanSq μ₀ t k)
    have hα : Delta.α μ₀ k t x 0 κ k =
        D/clockVar μ₀ t k := by simp [Delta.α, D]
    have hαh : Delta.α μ₀ k t x h κ k =
        (D+h)/clockVar μ₀ t k := by
      simp [Delta.α, D]
      ring
    have hβ : Delta.β k x κ k = -2*x := by simp [Delta.β, hsideK]
    have hf : Delta.floor μ₀ k t x h κ k =
        (D+h)^2/clockVar μ₀ t k+4*x^2*meanSq μ₀ t k := by
      rw [Delta.floor, hαh, hβ]
      field_simp [ne_of_gt hvk]
      ring
    rw [hα, hf]
    have hW' : W ≠ 0 := ne_of_gt hw
    have hrec : 1/(1/W) = W := by field_simp
    rw [hrec]
    have hrow0 := row_identity D h (clockVar μ₀ t k)
      (meanSq μ₀ t k) (-2*x) W P (chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t k)
      (ne_of_gt hvk) hW'
    have hDplus : D+h=axH x δ κ := by
      dsimp [D]
      linear_combination hKhot
    rw [hDplus] at hrow0
    rw [hDplus]
    convert hrow0 using 1 <;> field_simp [hW', ne_of_gt hvk] <;> ring
  have hrowI := hrow i hi
  have hrowJ := hrow j hj
  have hsum :
      (Q/2-(κ-2*x)^2*meanSq μ₀ t i-
        (x*clockVarHalf μ₀ t i+h+
          κ*(Ray.Jpool μ₀ k t i-Ray.side k i*meanSq μ₀ t i)-U)^2/
          clockVar μ₀ t i) / U +
      (Q/2-(κ-2*x)^2*meanSq μ₀ t j-
        (x*clockVarHalf μ₀ t j+h+
          κ*(Ray.Jpool μ₀ k t j-Ray.side k j*meanSq μ₀ t j)-U)^2/
          clockVar μ₀ t j) / U +
      (U-2*h)*(chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t i+
        chordInfo μ₀ δ (((3:ℕ):ℝ)/order 3) t j) ≤
      (Q-2*(κ-2*x)^2*BC x δ-2*(axC x δ κ-U)^2/VC x δ)/U +
        (U-2*h)*IC x δ := by
    rw [hIchord]
    have hsumVpos : 0 < clockVar μ₀ t i + clockVar μ₀ t j := add_pos hvi hvj
    have hvc : VC x δ ≠ 0 := by
      have h2 : 0 < 2*VC x δ := by rw [← hVcold]; exact hsumVpos
      linarith
    have hJensen := two_square_jensen
      (x*clockVarHalf μ₀ t i+h+
        κ*(Ray.Jpool μ₀ k t i-Ray.side k i*meanSq μ₀ t i)-U)
      (x*clockVarHalf μ₀ t j+h+
        κ*(Ray.Jpool μ₀ k t j-Ray.side k j*meanSq μ₀ t j)-U)
      (clockVar μ₀ t i) (clockVar μ₀ t j) U hvi hvj hu
    let a := x*clockVarHalf μ₀ t i+h+
      κ*(Ray.Jpool μ₀ k t i-Ray.side k i*meanSq μ₀ t i)-U
    let b := x*clockVarHalf μ₀ t j+h+
      κ*(Ray.Jpool μ₀ k t j-Ray.side k j*meanSq μ₀ t j)-U
    have hsumA : a+b=2*(axC x δ κ-U) := by dsimp [a,b]; linarith [hKcold]
    have hJbase : a^2/(U*clockVar μ₀ t i) + b^2/(U*clockVar μ₀ t j) ≥
        2*(axC x δ κ-U)^2/(U*VC x δ) := by
      calc
        _ ≥ (a+b)^2/(U*(clockVar μ₀ t i+clockVar μ₀ t j)) := by
          simpa [a,b] using hJensen
        _ = 2*(axC x δ κ-U)^2/(U*VC x δ) := by
          rw [hsumA,hVcold]
          field_simp [hu.ne',hvc]
    have hJterm : a^2/clockVar μ₀ t i/U + b^2/clockVar μ₀ t j/U ≥
        (2*(axC x δ κ-U)^2/VC x δ)/U := by
      convert hJbase using 1 <;> field_simp [hu.ne', hvi.ne', hvj.ne', hvc]
    have hBterm :
        ((κ-2*x)^2*meanSq μ₀ t i)/U + ((κ-2*x)^2*meanSq μ₀ t j)/U =
          (2*(κ-2*x)^2*BC x δ)/U := by
      rw [← add_div, ← mul_add, hBcold]
      ring
    have hArithL :
        (Q/2-(κ-2*x)^2*meanSq μ₀ t i-a^2/clockVar μ₀ t i)/U +
        (Q/2-(κ-2*x)^2*meanSq μ₀ t j-b^2/clockVar μ₀ t j)/U =
        Q/U-((κ-2*x)^2*meanSq μ₀ t i)/U-((κ-2*x)^2*meanSq μ₀ t j)/U-
          a^2/clockVar μ₀ t i/U-b^2/clockVar μ₀ t j/U := by ring
    have hArithR :
        (Q-2*(κ-2*x)^2*BC x δ-2*(axC x δ κ-U)^2/VC x δ)/U =
        Q/U-(2*(κ-2*x)^2*BC x δ)/U-
          (2*(axC x δ κ-U)^2/VC x δ)/U := by ring
    rw [hArithL,hArithR]
    linarith [hJterm,hBterm]
  unfold Delta.price weights invoice
  simp only [Pi.zero_apply, add_zero, zero_div]
  rw [Early.triple hi hj hij]
  change _ ≤ amount x δ κ P Q W U
  rw [hrowHot, hrowI, hrowJ]
  unfold amount
  have hrI := hsum
  linarith

#print axioms amount_bound

end Pivot
end Prompt
end Dual
end
end Landau.Sharp
