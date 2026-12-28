module
public import Sharp.TriMoment28Margin
public import Sharp.TriMoment28CovBounds
public import Sharp.TriMoment28MeanBounds
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

open Digits
namespace Estimates
variable {Q : ℕ → ℝ} {N : ℕ → ℕ}

set_option exponentiation.threshold 1600
set_option maxRecDepth 6500
set_option maxHeartbeats 16000000

theorem gammaSq_check :
    verify ⟨2^1120,118⟩ band dummy
      (margin Digits.Uni.Cov.Gamma.factor 69 100 11941417688200 Digits.Uni.Cov.Gamma.poly) = true := by
  rfl

theorem Approach.gammaSq_margin (H : Approach Q N q) :
    Within (fun n => costAt Cov.model Input.gammaSq
      (fun z => 32*((scaleFactor z*lower z*upper z)^2)) (Q n) (N n)) (69/100-(1-q)/200) := by
  let _ : Nonempty Digits.Uni.Cov.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Cov.Gamma.row 32
  · exact Cov.Gamma.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := inside_target (T:=Digits.Uni.Cov.data) (m:=1) (by decide)
      (by decide) (by decide) (by decide) Digits.Uni.Cov.Gamma.collapse
      gammaSq_check ⟨H.band.1,H.band.2.le⟩
    change 32 * weighted q (Digits.Uni.Cov.data.sol q) Digits.Uni.Cov.Gamma.row ≤ _
    rw [Digits.Uni.Cov.Gamma.factor] at hb
    simp at hb
    linarith only [hb]

theorem cross_check :
    verify ⟨2^1120,118⟩ band dummy
      (margin Digits.Uni.Cov.Cross.factor 31 100 185910725 Digits.Uni.Cov.Cross.poly) = true := by
  rfl

theorem Approach.cross_margin (H : Approach Q N q) :
    Within (fun n => costAt Cov.model Input.cross
      (fun z => 16*((scaleFactor z*lower z*upper z)^2)) (Q n) (N n)) (31/100-(1-q)/200) := by
  let _ : Nonempty Digits.Uni.Cov.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Cov.Cross.row 16
  · exact Cov.Cross.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := inside_target (T:=Digits.Uni.Cov.data) (m:=1) (by decide)
      (by decide) (by decide) (by decide) Digits.Uni.Cov.Cross.collapse
      cross_check ⟨H.band.1,H.band.2.le⟩
    change 16 * weighted q (Digits.Uni.Cov.data.sol q) Digits.Uni.Cov.Cross.row ≤ _
    rw [Digits.Uni.Cov.Cross.factor] at hb
    simp at hb
    linarith only [hb]

theorem diffSq_check :
    verify ⟨2^1120,118⟩ band dummy
      (margin Digits.Uni.Cov.Difference.factor 63 100 385 Digits.Uni.Cov.Difference.poly) = true := by
  rfl

theorem Approach.diffSq_margin (H : Approach Q N q) :
    Within (fun n => costAt Cov.model Input.diffSq
      (fun z => 32*((scaleFactor z*lower z*upper z)^2)) (Q n) (N n)) (63/100-(1-q)/200) := by
  let _ : Nonempty Digits.Uni.Cov.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Cov.Difference.row 32
  · exact Cov.Difference.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := inside_target (T:=Digits.Uni.Cov.data) (m:=1) (by decide)
      (by decide) (by decide) (by decide) Digits.Uni.Cov.Difference.collapse
      diffSq_check ⟨H.band.1,H.band.2.le⟩
    change 32 * weighted q (Digits.Uni.Cov.data.sol q) Digits.Uni.Cov.Difference.row ≤ _
    rw [Digits.Uni.Cov.Difference.factor] at hb
    simp at hb
    linarith only [hb]

theorem trace2_check :
    verify ⟨2^1120,118⟩ band dummy
      (margin Digits.Uni.Cov.Trace.factor 7 4 2 Digits.Uni.Cov.Trace.poly) = true := by
  rfl

theorem Approach.trace2_margin (H : Approach Q N q) :
    Within (fun n => costAt Cov.model Input.trace2
      (fun z => 2*(lower z*upper z)) (Q n) (N n)) (7/4-(1-q)/200) := by
  let _ : Nonempty Digits.Uni.Cov.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Cov.Trace.row 1
  · exact Cov.Trace.expansion
  · fun_prop
  · have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := inside_target (T:=Digits.Uni.Cov.data) (m:=2) (by decide)
      (by decide) (by decide) (by decide) Digits.Uni.Cov.Trace.collapse
      trace2_check ⟨H.band.1,H.band.2.le⟩
    change 1 * weighted q (Digits.Uni.Cov.data.sol q) Digits.Uni.Cov.Trace.row ≤ _
    rw [Digits.Uni.Cov.Trace.factor] at hb
    simp at hb
    linarith only [hb]

theorem trace4_check :
    verify ⟨2^1120,118⟩ band dummy
      (margin Digits.Uni.Cov.TraceSq.factor 9 2 140 Digits.Uni.Cov.TraceSq.poly) = true := by
  rfl

theorem Approach.trace4_margin (H : Approach Q N q) :
    Within (fun n => costAt Cov.model Input.trace4
      (fun z => 4*((lower z*upper z)^2)) (Q n) (N n)) (9/2-(1-q)/200) := by
  let _ : Nonempty Digits.Uni.Cov.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Cov.TraceSq.row 1
  · exact Cov.TraceSq.expansion
  · fun_prop
  · have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := inside_target (T:=Digits.Uni.Cov.data) (m:=4) (by decide)
      (by decide) (by decide) (by decide) Digits.Uni.Cov.TraceSq.collapse
      trace4_check ⟨H.band.1,H.band.2.le⟩
    change 1 * weighted q (Digits.Uni.Cov.data.sol q) Digits.Uni.Cov.TraceSq.row ≤ _
    rw [Digits.Uni.Cov.TraceSq.factor] at hb
    simp at hb
    linarith only [hb]

#print axioms Approach.gammaSq_margin
#print axioms Approach.cross_margin
#print axioms Approach.diffSq_margin
#print axioms Approach.trace2_margin
#print axioms Approach.trace4_margin

end Estimates

end
end Landau.Sharp.TriMoment
