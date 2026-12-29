module
public import Sharp.Trace29TailObservation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Trace29Tail
open Chime (Moments)
open Lyre (Light)
open Tangent
open ShadowLaw
variable {q : ℕ} {k : Fin (q+1)} {v x y : Space (q+1)}

theorem observation_norm_bound (hq : 0 < q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y, ‖ShadowLaw.unscale k v x 1 y‖ ≤
      C * (1+r2 (Tangent.first k v y)+|Tangent.last k v y|) := by
  let w : ℝ := Tangent.width q (v k)
  let cscale : ℝ := ShadowLaw.coldScale q
  let hscale : ℝ := ShadowLaw.hotScale q
  let cv := ∑ j : Fin q, |Tangent.side k v j|
  let cc : ℝ := |v k| + |v k/(q*w)| * (cv*Real.sqrt w+w/2)
  let coldC : ℝ := ‖x‖+Real.sqrt w/cscale
  let hotC : ℝ := (Tangent.height q+cc+2*|v k|)/hscale
  let C : ℝ := max coldC hotC
  have hCbase : 0 ≤ C := by
    have hw0 : 0 ≤ w := (Tangent.width_pos hq _).le
    have hc0 : 0 < cscale := ShadowLaw.coldScale_pos hq
    exact le_trans (by dsimp [coldC]; positivity) (le_max_left _ _)
  have hC : 0 ≤ (q+1:ℝ)*C+1 := by positivity
  refine ⟨(q+1:ℝ)*C+1,hC,?_⟩
  intro y
  let A : ℝ := r2 (Tangent.first k v y)
  let W : ℝ := 1+A+|Tangent.last k v y|
  have hw : 0 < w := by dsimp [w]; exact Tangent.width_pos hq _
  have hc : 0 < cscale := by dsimp [cscale]; exact ShadowLaw.coldScale_pos hq
  have hh : 0 < hscale := by dsimp [hscale]; exact ShadowLaw.hotScale_pos hq
  have hheight : 0 < Tangent.height q := Tangent.height_pos hq
  have hA : 0 ≤ A := by dsimp [A]; exact r2_nonneg _
  have hW : 1 ≤ W := by
    dsimp [W,A]
    nlinarith [r2_nonneg (Tangent.first k v y), abs_nonneg (Tangent.last k v y)]
  have hWnonneg : 0 ≤ W := le_trans (by norm_num) hW
  have hrootA : Real.sqrt A ≤ 1+A := sqrt_r2_le_one_add (Tangent.first k v y)
  have hcoordSide (j : Fin q) : |Tangent.side k y j| ≤ Real.sqrt w*(1+A) := by
    have h := normalized_side_coord (k:=k) (v:=v) (y:=y) hq j
    have hroot : Real.sqrt (w*A) ≤ Real.sqrt w*(1+A) := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · calc
          w*A ≤ w*(1+A)^2 := by gcongr; nlinarith [hA]
          _ = (Real.sqrt w*(1+A))^2 := by rw [mul_pow,Real.sq_sqrt hw.le]
    exact h.trans hroot
  have hcross :
      (∑ j : Fin q, |Tangent.side k v j*Tangent.side k y j|) ≤
        cv*(Real.sqrt w*(1+A)) := by
    calc
      (∑ j : Fin q, |Tangent.side k v j*Tangent.side k y j|) ≤
          ∑ j : Fin q, |Tangent.side k v j| * (Real.sqrt w*(1+A)) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (hcoordSide j) (abs_nonneg _)
      _ = cv*(Real.sqrt w*(1+A)) := by rw [← Finset.sum_mul]
  have hinner : |∑ j : Fin q,
      (Tangent.side k v j*Tangent.side k y j+(Tangent.side k y j)^2/2)| ≤
        (cv*Real.sqrt w+w/2)*(1+A) := by
    have hAbs := Finset.abs_sum_le_sum_abs (s := Finset.univ)
      (f := fun j : Fin q => Tangent.side k v j*Tangent.side k y j+
        (Tangent.side k y j)^2/2)
    have hterm (j : Fin q) :
        |Tangent.side k v j*Tangent.side k y j+(Tangent.side k y j)^2/2| ≤
          |Tangent.side k v j*Tangent.side k y j|+(Tangent.side k y j)^2/2 := by
      have hsq : 0 ≤ (Tangent.side k y j)^2/2 := by positivity
      calc
        |Tangent.side k v j*Tangent.side k y j+(Tangent.side k y j)^2/2| ≤
            |Tangent.side k v j*Tangent.side k y j|+
              |(Tangent.side k y j)^2/2| := abs_add_le _ _
        _ = |Tangent.side k v j*Tangent.side k y j|+(Tangent.side k y j)^2/2 := by
              rw [abs_of_nonneg hsq]
    have hsumSq : (∑ j : Fin q, (Tangent.side k y j)^2) = w*A :=
      normalized_side_r2 (k:=k) (v:=v) (y:=y) hq
    calc
      |∑ j : Fin q, (Tangent.side k v j*Tangent.side k y j+
          (Tangent.side k y j)^2/2)| ≤
          ∑ j : Fin q, (|Tangent.side k v j*Tangent.side k y j|+
            (Tangent.side k y j)^2/2) := by
              exact hAbs.trans (Finset.sum_le_sum (fun j hj => hterm j))
      _ = (∑ j : Fin q, |Tangent.side k v j*Tangent.side k y j|)+
            (∑ j : Fin q, (Tangent.side k y j)^2)/2 := by
              rw [Finset.sum_add_distrib, Finset.sum_div]
      _ ≤ cv*(Real.sqrt w*(1+A))+(w*A)/2 := by
            rw [hsumSq]
            exact add_le_add hcross le_rfl
      _ ≤ (cv*Real.sqrt w+w/2)*(1+A) := by nlinarith [hA, sq_nonneg A]
  have hcorr : |Tangent.correction k v 1 (Tangent.side k y)| ≤ cc*(1+A) := by
    unfold Tangent.correction
    have hcoeff : 0 ≤ |v k/(q*w)| := abs_nonneg _
    calc
      |v k*1+v k/(q*w) * ∑ j : Fin q,
        (Tangent.side k v j*Tangent.side k y j+(Tangent.side k y j)^2/2)| ≤
          |v k|+|v k/(q*w)| *
            |∑ j : Fin q,
              (Tangent.side k v j*Tangent.side k y j+(Tangent.side k y j)^2/2)| := by
                calc
                  |v k*1+v k/(q*w) * ∑ j : Fin q,
                    (Tangent.side k v j*Tangent.side k y j+(Tangent.side k y j)^2/2)| ≤
                      |v k*1|+|v k/(q*w) * ∑ j : Fin q,
                      (Tangent.side k v j*Tangent.side k y j+(Tangent.side k y j)^2/2)| := abs_add_le _ _
                  _ = |v k|+|v k/(q*w)| *
                        |∑ j : Fin q,
                          (Tangent.side k v j*Tangent.side k y j+(Tangent.side k y j)^2/2)| := by
                        rw [abs_mul]
                        simp [abs_mul]
      _ ≤ |v k|+|v k/(q*w)| * ((cv*Real.sqrt w+w/2)*(1+A)) := by
        calc
          |v k|+|v k/(q*w)| *
              |∑ j : Fin q,
                (Tangent.side k v j*Tangent.side k y j+(Tangent.side k y j)^2/2)| =
              |v k/(q*w)| *
                |∑ j : Fin q,
                  (Tangent.side k v j*Tangent.side k y j+(Tangent.side k y j)^2/2)|+
                |v k| := by ring
          _ ≤ |v k/(q*w)| * ((cv*Real.sqrt w+w/2)*(1+A))+|v k| :=
              add_le_add_left (mul_le_mul_of_nonneg_left hinner hcoeff) (|v k|)
          _ = |v k|+|v k/(q*w)| * ((cv*Real.sqrt w+w/2)*(1+A)) := by ring
      _ ≤ cc*(1+A) := by
        change |v k|+|v k/(q*w)| * ((cv*Real.sqrt w+w/2)*(1+A)) ≤
          (|v k|+|v k/(q*w)| * (cv*Real.sqrt w+w/2))*(1+A)
        have hvk : |v k| ≤ |v k| * (1+A) := by
          calc
            |v k| = |v k| * 1 := by ring
            _ ≤ |v k| * (1+A) :=
              mul_le_mul_of_nonneg_left (by linarith [hA]) (abs_nonneg _)
        have hB : 0 ≤ |v k/(q*w)| * (cv*Real.sqrt w+w/2) := by positivity
        calc
          |v k|+|v k/(q*w)| * ((cv*Real.sqrt w+w/2)*(1+A)) =
              |v k|+(|v k/(q*w)| * (cv*Real.sqrt w+w/2))*(1+A) := by ring
          _ ≤ |v k| * (1+A)+(|v k/(q*w)| * (cv*Real.sqrt w+w/2))*(1+A) := by
            nlinarith [hvk]
          _ = (|v k|+|v k/(q*w)| * (cv*Real.sqrt w+w/2))*(1+A) := by ring
  have hyk : y k = Tangent.height q*Tangent.last k v y-
      Tangent.correction k v 1 (Tangent.side k y) := by
    have hh' : Tangent.last k v y =
        (y k+Tangent.correction k v 1 (Tangent.side k y))/Tangent.height q := by
      rfl
    rw [hh']
    field_simp [ne_of_gt hheight]
    ring
  have hykBound : |y k| ≤ (Tangent.height q+cc)*W := by
    rw [hyk]
    have h := abs_sub (Tangent.height q*Tangent.last k v y)
      (Tangent.correction k v 1 (Tangent.side k y))
    have hmul : |Tangent.height q*Tangent.last k v y| ≤
        Tangent.height q*|Tangent.last k v y| := by
      rw [abs_mul,abs_of_nonneg hheight.le]
    have hlast : |Tangent.last k v y| ≤ W := by dsimp [W]; linarith
    have hA' : 1+A ≤ W := by dsimp [W]; linarith [abs_nonneg (Tangent.last k v y)]
    have hcorr' : |Tangent.correction k v 1 (Tangent.side k y)| ≤ cc*W :=
      (hcorr.trans (mul_le_mul_of_nonneg_left hA' (by dsimp [cc]; positivity)))
    calc
      |Tangent.height q*Tangent.last k v y-
          Tangent.correction k v 1 (Tangent.side k y)| ≤
          |Tangent.height q*Tangent.last k v y|+
            |Tangent.correction k v 1 (Tangent.side k y)| := abs_sub _ _
      _ ≤ Tangent.height q*W+cc*W := add_le_add (hmul.trans (mul_le_mul_of_nonneg_left hlast hheight.le)) hcorr'
      _ = (Tangent.height q+cc)*W := by ring
  have hcoord (i : Fin (q+1)) :
      |ShadowLaw.unscale k v x 1 y i| ≤ C*W := by
    by_cases hi : i=k
    · subst i
      simp only [ShadowLaw.unscale, ite_true]
      have hnum : |y k+2*v k| ≤
          (Tangent.height q+cc+2*|v k|)*W := by
        calc
          |y k+2*v k| ≤ |y k|+2*|v k| := by
            calc
              |y k+2*v k| ≤ |y k|+|2*v k| := abs_add_le _ _
              _ = |y k|+2*|v k| := by simp [abs_mul]
          _ ≤ (Tangent.height q+cc)*W+2 * |v k| * W := by
            have hv : 2 * |v k| ≤ 2 * |v k| * W := by
              calc
                2 * |v k| = 2 * |v k| * 1 := by ring
                _ ≤ 2 * |v k| * W := mul_le_mul_of_nonneg_left hW (by positivity)
            exact add_le_add hykBound hv
          _ = (Tangent.height q+cc+2*|v k|)*W := by ring
      have hhot : (Tangent.height q+cc+2*|v k|)/hscale ≤ C := by
        dsimp [C,hotC]
        exact le_max_right _ _
      have : |(y k+2*v k)/hscale| ≤
          ((Tangent.height q+cc+2*|v k|)/hscale)*W := by
        rw [abs_div,abs_of_pos hh]
        exact (div_le_div_of_nonneg_right hnum (le_of_lt hh)).trans_eq (by ring)
      simpa [hscale] using this.trans (mul_le_mul_of_nonneg_right hhot hWnonneg)
    · unfold ShadowLaw.unscale
      simp [hi]
      have hxcoord : |x i| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using (norm_le_pi_norm x i)
      have hycoord := ambient_side_coord (k:=k) (i:=i) (v:=v) (y:=y) hq hi
      have hcold : ‖x‖+Real.sqrt w/cscale ≤ C := by
        dsimp [C,coldC,w,cscale]
        exact le_max_left _ _
      have hdiv : |y i/cscale| ≤ (Real.sqrt w/cscale)*(1+A) := by
        rw [abs_div,abs_of_pos hc]
        have hhyp : |y i| / cscale ≤ Real.sqrt w*(1+A)/cscale :=
          div_le_div_of_nonneg_right (by simpa [w,A] using hycoord) hc.le
        calc
          |y i|/cscale ≤ Real.sqrt w*(1+A)/cscale := hhyp
          _ = (Real.sqrt w/cscale)*(1+A) := by ring
      have hsum : |x i+y i/cscale| ≤
          (‖x‖+Real.sqrt w/cscale)*W := by
        calc
          |x i+y i/cscale| ≤ |x i|+|y i/cscale| := abs_add_le _ _
          _ ≤ ‖x‖+(Real.sqrt w/cscale)*(1+A) := add_le_add hxcoord hdiv
          _ ≤ (‖x‖+Real.sqrt w/cscale)*W := by
            have hA' : 1+A ≤ W := by dsimp [W]; linarith [abs_nonneg (Tangent.last k v y)]
            have hs : 0 ≤ Real.sqrt w/cscale := div_nonneg (Real.sqrt_nonneg w) hc.le
            have hs1 : (Real.sqrt w/cscale)*(1+A) ≤ (Real.sqrt w/cscale)*W :=
              mul_le_mul_of_nonneg_left hA' hs
            have hxw : ‖x‖ ≤ ‖x‖*W := by
              calc ‖x‖ = ‖x‖*1 := by ring
                   _ ≤ ‖x‖*W := mul_le_mul_of_nonneg_left hW (norm_nonneg _)
            nlinarith [hs1, hxw, mul_nonneg hs (le_trans (by norm_num) hW)]
      exact hsum.trans (mul_le_mul_of_nonneg_right hcold hWnonneg)
  have hr2out : r2 (ShadowLaw.unscale k v x 1 y) ≤
      (q+1:ℝ)*(C*W)^2 := by
    unfold r2
    calc
      (∑ i : Fin (q+1), (ShadowLaw.unscale k v x 1 y i)^2) ≤
          ∑ i : Fin (q+1), (C*W)^2 := by
            apply Finset.sum_le_sum
            intro i hi
            rcases abs_le.mp (hcoord i) with ⟨hlo,hhi⟩
            nlinarith [hlo,hhi]
      _ = (q+1:ℝ)*(C*W)^2 := by simp
  have hCbase : 0 ≤ C := by
    dsimp [C,coldC]
    positivity
  have hq1 : 1 ≤ (q+1:ℝ) := by exact_mod_cast (Nat.le_add_left 1 q)
  have hmajor : r2 (ShadowLaw.unscale k v x 1 y) ≤ (((q+1:ℝ)*C+1)*W)^2 := by
    calc
      r2 (ShadowLaw.unscale k v x 1 y) ≤ (q+1:ℝ)*(C*W)^2 := hr2out
      _ ≤ (((q+1:ℝ)*C+1)*W)^2 := by
        have hbase : (q+1:ℝ)*(C*W)^2 ≤ ((q+1:ℝ)*C*W)^2 := by
          have hn : 0 ≤ (q+1:ℝ)*((q+1:ℝ)-1) :=
            mul_nonneg (by linarith [hq1]) (by linarith [hq1])
          nlinarith [mul_nonneg hn (sq_nonneg (C*W))]
        have hstep : 0 ≤ (q+1:ℝ)*C*W := mul_nonneg (mul_nonneg (by positivity) hCbase) hWnonneg
        have hbig : (q+1:ℝ)*C*W ≤ ((q+1:ℝ)*C+1)*W := by nlinarith [hW]
        exact hbase.trans ((sq_le_sq₀ hstep (le_trans hstep hbig)).mpr hbig)
  calc
    ‖ShadowLaw.unscale k v x 1 y‖ ≤ Real.sqrt (r2 (ShadowLaw.unscale k v x 1 y)) :=
      Real.le_sqrt_of_sq_le (Landau.Velocity.Walk.norm_sq _)
    _ ≤ Real.sqrt ((((q+1:ℝ)*C+1)*W)^2) := Real.sqrt_le_sqrt hmajor
    _ = ((q+1:ℝ)*C+1)*W := Real.sqrt_sq_eq_abs _ ▸ abs_of_nonneg (mul_nonneg hC hWnonneg)

theorem observation_light {l : ℝ} (hq : 0 < q) (hl : 0 ≤ l) :
    Lyre.Light (ShadowLaw.observation k l v x) := by
  have hc : 0 ≤ (2:ℝ)*l := mul_nonneg (by norm_num) hl
  obtain ⟨B,P,hP,hB,hi,hident⟩ := Tangent.path_identification hq hc k v
  obtain ⟨a₀,ha₀,hpath⟩ := pathLaw_one_exp hq hB (Tangent.floorVar q (2*l)) (Tangent.offset k v)
  obtain ⟨C,hC,hboundAll⟩ := observation_norm_bound (k:=k) (v:=v) (x:=x) hq
  let K : ℝ := C+1
  let a : ℝ := a₀/(2*K)
  have hK : 0 < K := by dsimp [K]; linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have hak : a*K ≤ a₀ := by dsimp [a]; field_simp; linarith [ha₀]
  let N : Space (q+1) → ℝ := fun y => Real.exp (a*‖ShadowLaw.unscale k v x 1 y‖)
  let F : Space (q+1) → ℝ := fun y => Real.exp (a*‖y‖)
  let G : Space q × ℝ → ℝ := fun z => Real.exp (a*K*(1+r2 z.1+|z.2|))
  have hGmeas : Measurable G := by
    dsimp [G]
    unfold r2
    fun_prop
  have hGpath : Integrable G (pathLaw P B (Tangent.floorVar q (2*l)) (Tangent.offset k v)) := by
    have hbase : Integrable
        (fun z : Space q × ℝ => Real.exp (a₀*(r2 z.1+|z.2|)))
        (pathLaw P B (Tangent.floorVar q (2*l)) (Tangent.offset k v)) := hpath
    have hmajor : ∀ z : Space q × ℝ, G z ≤
        Real.exp (a*K)*Real.exp (a₀*(r2 z.1+|z.2|)) := by
      intro z
      change Real.exp (a*K*(1+r2 z.1+|z.2|)) ≤ _
      rw [show a*K*(1+r2 z.1+|z.2|) = a*K+a*K*(r2 z.1+|z.2|) by ring,
        Real.exp_add]
      apply mul_le_mul_of_nonneg_left
      · apply Real.exp_le_exp.mpr
        exact mul_le_mul_of_nonneg_right hak (add_nonneg (r2_nonneg _) (abs_nonneg _))
      · exact (Real.exp_pos _).le
    apply (hbase.const_mul (Real.exp (a*K))).mono' hGmeas.aestronglyMeasurable
    filter_upwards with z
    change |G z| ≤ _
    rw [abs_of_nonneg (by positivity : 0 ≤ G z)]
    exact hmajor z
  have hmNorm : Measurable (Tangent.normalize k v 1) := (Tangent.normalize_cont k v 1).measurable
  have hcomp : Integrable (fun y : Space (q+1) => G (Tangent.normalize k v 1 y))
      (Moving.tangent k (2*l) v) := by
    have hmapped : Integrable G
        (Measure.map (Tangent.normalize k v 1) (Moving.tangent k (2*l) v)) := by
      rw [hident]
      exact hGpath
    exact (integrable_map_measure hGmeas.aestronglyMeasurable hmNorm.aemeasurable).mp hmapped
  have hNmeas : Measurable N := by
    dsimp [N]
    exact Real.measurable_exp.comp (((ShadowLaw.unscale_cont k v x 1).norm.const_mul a).measurable)
  have hNle : ∀ y : Space (q+1), N y ≤ G (Tangent.normalize k v 1 y) := by
    intro y
    have hb := hboundAll y
    have hnorm : ‖ShadowLaw.unscale k v x 1 y‖ ≤ K*
        (1+r2 (Tangent.first k v y)+|Tangent.last k v y|) := by
      calc
        ‖ShadowLaw.unscale k v x 1 y‖ ≤ C*(1+r2 (Tangent.first k v y)+|Tangent.last k v y|) := hb
        _ ≤ (C+1)*(1+r2 (Tangent.first k v y)+|Tangent.last k v y|) := by
          apply mul_le_mul_of_nonneg_right _
            (add_nonneg (add_nonneg (by norm_num) (r2_nonneg (Tangent.first k v y)))
              (abs_nonneg _))
          linarith [hC]
    have hnorm' := mul_le_mul_of_nonneg_left hnorm ha.le
    apply Real.exp_le_exp.mpr
    simpa [N,G,K,Tangent.first,Tangent.last,Tangent.normalize,mul_assoc] using hnorm'
  have hNsource : Integrable N (Moving.tangent k (2*l) v) := by
    apply hcomp.mono' hNmeas.aestronglyMeasurable
    filter_upwards with y
    change |N y| ≤ _
    rw [abs_of_nonneg (by positivity : 0 ≤ N y)]
    exact hNle y
  have hFobs : Integrable F (ShadowLaw.observation k l v x) := by
    have hm : Measurable (ShadowLaw.unscale k v x 1) :=
      (ShadowLaw.unscale_cont k v x 1).measurable
    have hFmeas : Measurable F := by
      dsimp [F]
      exact Real.measurable_exp.comp (((continuous_norm : Continuous fun y : Space (q+1) => ‖y‖).const_mul a).measurable)
    have hmap := (integrable_map_measure hFmeas.aestronglyMeasurable hm.aemeasurable).mpr hNsource
    simpa [ShadowLaw.observation,F,N] using hmap
  exact ⟨a,ha,hFobs⟩

theorem observation_moments {l : ℝ} (hq : 0 < q) (hl : 0 ≤ l) :
    Chime.Moments (ShadowLaw.observation k l v x) :=
  moments_of_light (observation_light (k:=k) (v:=v) (x:=x) hq hl)

end Trace29Tail
end
end Landau.Sharp
