module
public import Sharp.Spin29UniformBudget
public import Sharp.Spin29First
public import Sharp.SplitHeat29TangentAbsorb
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff RealInnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Tangent
open Turn Orbit

private theorem band_inverse_square {d : ℕ} (hd : 2 ≤ d) {s : ℝ}
    (hs : 0 < s) (hsHalf : s ≤ 1/2) :
    (bandClock d 0 s)⁻¹ ≤ 1/s^2 := by
  have hscale : s ≤ scale s := by
    have he : 1+2*s ≤ Real.exp (2*s) := by
      simpa [add_comm] using Real.add_one_le_exp (2*s)
    have hrec : Real.exp (-2*s) ≤ 1/(1+2*s) := by
      have hneg : -2*s = -(2*s) := by ring
      rw [hneg,Real.exp_neg]
      have hpos : 0 < 1+2*s := by positivity
      have hdiv : 1 / Real.exp (2*s) ≤ 1 / (1+2*s) := by
        apply (div_le_div_iff₀ (Real.exp_pos (2*s)) hpos).2
        nlinarith [he]
      simpa [one_div] using hdiv
    have hfrac : s ≤ 2*s/(1+2*s) := by
      rw [le_div_iff₀ (by positivity : 0 < 1+2*s)]
      nlinarith [hsHalf]
    have hid : 1-1/(1+2*s) = 2*s/(1+2*s) := by
      field_simp [ne_of_gt (by positivity : 0 < 1+2*s)]
      ring
    unfold scale
    linarith [hrec,hfrac,hid]
  have hband := bandClock_lower hd (by norm_num : (0:ℝ) ≤ 0)
    (by norm_num : (0:ℝ) ≤ 1) hs.le
  have hscale0 : 0 ≤ scale s := (scale_range hs).1.le
  have hlow : s^2 ≤ bandClock d 0 s := by
    have hh : s*s ≤ scale s*scale s := mul_le_mul hscale hscale hs.le hscale0
    have hband' : scale s*scale s ≤ bandClock d 0 s := by simpa using hband
    simpa [pow_two] using hh.trans hband'
  have hbandpos : 0 < bandClock d 0 s := lt_of_lt_of_le (sq_pos_of_pos hs) hlow
  have hinv : 1 / bandClock d 0 s ≤ 1/s^2 := by
    field_simp [ne_of_gt hbandpos,ne_of_gt (sq_pos_of_pos hs)]
    nlinarith [hlow]
  simpa [one_div] using hinv

theorem tagged_cold_pair_fisher {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι]
    {B : Cloud ι d} {T : ℝ} (hd : 3 ≤ d) (hT : 0 < T) (hT1 : T ≤ 1/2)
    (hs : Standard B.start) (hr : Rich B.start) (k : Fin d)
    (hk : ∀ q, Velocity.diagonal B.start q ≤ Velocity.diagonal B.start k)
    (label : ι) {i j : Fin d} (hik : i ≠ k) (hjk : j ≠ k) (hij : i ≠ j)
    (hExp : 1/2 ≤ Real.exp (-fast d*T/2))
    (hMhot : ∀ s ∈ Ioo (T/2) T, T ≤ prescribed B.start s k)
    (hMcold : ∀ s ∈ Ioo (T/2) T, ∀ q, q ≠ k →
      1/2 ≤ prescribed B.start s q)
    (hdi : 1/2 ≤ diffusivity B.start i) :
    ∫ x, (rot i j (tagLogKernel B 0 T label) x)^2 ∂law (tagLogKernel B 0 T label) ≤
      2*(64*((B.z label i)^2+(B.z label j)^2+(diffusivity B.start i-diffusivity B.start j)^2)+
        8*(diffusivity B.start i-diffusivity B.start j)^2)/T := by
  let μ := B.start
  let p : Space d := axis k (4/T) 4
  let A : Scheme d := SplitHeat.Orbit.clock.scheme μ k p T
  let ν : Curve d := tagFlow B label
  let u : Space d → ℝ := tagLogKernel B 0 T label
  let K₁ : ℝ → ℝ := provision μ p T (vSq (B.z label)) i j
  let I : ℝ → Space d := fun s _ => (bandClock d 0 s)⁻¹
  have hd2 : 2 ≤ d := by omega
  have hT1' : T ≤ 1 := hT1.trans (by norm_num)
  have hmin : MinDiffusion μ 0 := ⟨le_rfl,zero_le_one,hs.diffusivity_nonneg hd2⟩
  have hlogs : TagLogs B T (tagLogKernel B 0 T) :=
    tag_logs_of_deriv hd2 hs hmin
      (fun q => tag_branch_derivative hd2 hs hmin (B.z q)) hT
  have hνT : ν T = law u := by
    exact hlogs label |>.2
  have hp : ∀ q, 0 < p q := by
    intro q
    by_cases hq : q = k
    · subst q
      simpa [p,axis] using (div_pos (by norm_num : (0:ℝ) < 4) hT)
    · dsimp [p]
      simp [axis,hq]
  have hlevel : Level k p := by
    intro q r hq hr
    simp [p,axis,hq,hr]
  have hready := SplitHeat.Orbit.clock.ready
    (SplitHeat.Orbit.clock_valid T) hd2 hs hp hlevel
  have hTrace := Delta.Clock.trace SplitHeat.Orbit.clock
    hd2 hs hr hk hp T label
  have hmissing : missing k i j ≠ 0 := by
    unfold missing
    simp [off,star,hik,hjk,hij]
  have hAccount : Turn.Account A ν i j T K₁ := by
    simpa [A,ν,K₁,μ,p] using (hTrace.turn i j hmissing)
  have hScore : ∀ s ∈ Ioo (T/2) T,
      SplitHeat.ScoreBound (ν s) i (I s i) := by
    intro s hs'
    have hsp : 0 < s := by linarith [hs'.1]
    change SplitHeat.ScoreBound (tagFlow B label s) i ((bandClock d 0 s)⁻¹)
    exact Turn.gaussian_tag_score_bound d hd2 hs hr hsp label i
  have hInv : ∀ s ∈ Ioo (T/2) T, ∀ q, 1/(A.p s q) ≤ A.M s q := by
    intro s hs' q
    have hsp : T/2 ≤ s := hs'.1.le
    have hsT : s ≤ T := hs'.2.le
    exact Turn.line_axis_inverse_bound hd2 hT hT1' hsp hsT hExp
      (hMhot s hs') (hMcold s hs') q
  have hProb : ∀ s, 0 ≤ s → IsProbabilityMeasure (ν s) := hTrace.prob
  have hμlaw : Law A.M ν := by
    simpa [A,ν,μ] using hTrace.law
  have hK₁ : ∀ s ∈ Ioo (T/2) T,
      K₁ s ≤ 64*((B.z label i)^2+(B.z label j)^2+(diffusivity μ i-diffusivity μ j)^2) := by
    intro s hs'
    have hsp : 0 ≤ s := by linarith [hs'.1]
    have hsT : s ≤ T := hs'.2.le
    have hCw : 0 ≤ 4+4*(fast d-2) := by
      have hfast : 2 ≤ fast d := by
        unfold fast
        have hq := order_pos hd2
        have hfrac : 0 < 2/order d := div_pos (by norm_num) hq
        linarith
      nlinarith [hfast]
    have hCw16 : 4+4*(fast d-2) ≤ 16 := by
      have hdeq : (d:ℝ) = order d+1 := by simp [order]
      have hdreal : (3:ℝ) ≤ d := by exact_mod_cast hd
      have horder : 2 ≤ order d := by linarith
      have hqpos : 0 < order d := order_pos hd2
      have hquot : 2/order d ≤ 1 := (div_le_one hqpos).2 (by linarith)
      have hfast : fast d ≤ 5 := by
        unfold fast
        linarith [hquot]
      nlinarith [hfast]
    have hwi := Turn.line_cold_backweight_bound hd2 hT hT1' hik
    have hwj := Turn.line_cold_backweight_bound hd2 hT hT1' hjk
    have hsup := Turn.line_cold_supplement_bound hd2 hT hT1' hsp hsT hjk hdi
    have hbase := Turn.provision_cold_account_bound
      (μ:=μ) (p:=p) (z:=B.z label) (i:=i) (j:=j) (T:=T) (s:=s)
      (Cw:=4+4*(fast d-2)) (Cs:=48)
      (H:=(B.z label i)^2+(B.z label j)^2)
      (Δ₀:=diffusivity μ i-diffusivity μ j)
      hCw (by norm_num) hwi hwj le_rfl hsup
    have hnonneg : 0 ≤ (B.z label i)^2+(B.z label j)^2+
        (diffusivity μ i-diffusivity μ j)^2 := by positivity
    have hbound := mul_le_mul_of_nonneg_right (by nlinarith [hCw16]) hnonneg
    dsimp [K₁]
    exact (hbase.trans (by nlinarith [hbound]))
  have hI : ∀ s ∈ Ioo (T/2) T, I s i ≤ 1/s^2 := by
    intro s hs'
    have hsp : 0 < s := by linarith [hs'.1]
    have hsHalf : s ≤ 1/2 := le_trans hs'.2.le hT1
    simpa [I] using band_inverse_square hd2 hsp hsHalf
  have hI0 : ∀ s ∈ Ioo (T/2) T, 0 ≤ I s i := by
    intro s hs'
    have hp : 0 < bandClock d 0 s := by
      have hspos : 0 < s := by linarith [hs'.1]
      have hsScale : 0 < scale s := by
        unfold scale
        have he : Real.exp (-2*s) < 1 :=
          Real.exp_lt_one_iff.mpr (by linarith)
        linarith
      have hlow : scale s^2 ≤ bandClock d 0 s := by
        simpa [pow_two] using
          (bandClock_lower (d:=d) hd2 (δ:=0) (t:=s) (by norm_num) (by norm_num) hspos.le)
      have hsq : 0 < scale s^2 := sq_pos_of_pos hsScale
      linarith
    dsimp [I]
    exact inv_nonneg.mpr hp.le
  have hM : ∀ s ∈ Ioo (T/2) T, 1/2 ≤ A.M s j := by
    intro s hs'
    change 1/2 ≤ prescribed μ s j
    exact hMcold s hs' j hjk
  have hgap : ∀ s ∈ Ioo (T/2) T,
      (A.M s i-A.M s j)^2 ≤ (diffusivity μ i-diffusivity μ j)^2 := by
    intro s hs'
    have hf : 0 ≤ thermalFactor d s := (thermalFactor_pos d s).le
    have hf1 : thermalFactor d s ≤ 1 := thermalFactor_le hd2 (by linarith [hs'.1])
    have hfsq : (thermalFactor d s)^2 ≤ 1 := by nlinarith [hf,hf1]
    have hsq : (thermalFactor d s)^2 *
        (diffusivity μ i-diffusivity μ j)^2 ≤
        (diffusivity μ i-diffusivity μ j)^2 := calc
      _ ≤ 1*(diffusivity μ i-diffusivity μ j)^2 :=
        mul_le_mul_of_nonneg_right hfsq (sq_nonneg (diffusivity μ i-diffusivity μ j))
      _ = _ := by ring
    change (prescribed μ s i-prescribed μ s j)^2 ≤
      (diffusivity μ i-diffusivity μ j)^2
    rw [show prescribed μ s i-prescribed μ s j =
      thermalFactor d s*(diffusivity μ i-diffusivity μ j) by
        unfold prescribed; ring]
    nlinarith [hsq]
  have hTailν : Tails (ν T) := by
    simpa [ν,tagFlow] using hr.tail (B.z label) T hT
  have hDetectν : Detect (ν T) := by
    simpa [ν,tagFlow] using hr.detect (B.z label) T hT
  have hTail : Tails (law u) := hνT ▸ hTailν
  have hDetect : Detect (law u) := hνT ▸ hDetectν
  have hu : TagFields u := by simpa [u] using hlogs label |>.1
  let hLawProb : IsProbabilityMeasure (law u) := hνT ▸ hProb T hT.le
  letI := hLawProb
  have hpair := Dual.angular_fisher_of_cold_split_budget hT hT1' hνT
    hready.valid hμlaw hProb (by omega) hAccount hScore hInv
    (H:=(B.z label i)^2+(B.z label j)^2+(diffusivity μ i-diffusivity μ j)^2)
    (G:=(diffusivity μ i-diffusivity μ j)^2)
    (C₀:=64) (Cs:=0) (Cᵢ:=1) (Cg:=1)
    (by positivity) (by positivity) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun s hs' => by simpa [mul_zero,add_zero] using hK₁ s hs')
    hI hI0 hM (fun s hs' => by simpa [one_mul] using hgap s hs') hTail hDetect hu
  simpa [u] using hpair

end Tangent
end SplitHeat
end Dual
end
end Landau.Sharp
