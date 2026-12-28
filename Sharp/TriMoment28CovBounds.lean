module
public import Sharp.TriMoment28MeanBounds
public import Sharp.TriMoment28TestGamma
public import Sharp.TriMoment28TestCross
public import Sharp.TriMoment28TestDifference
public import Sharp.TriMoment28Cov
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

theorem Approach.gammaSq (H : Approach Q N q) :
    Within (fun n => costAt Cov.model Input.gammaSq
      (fun z => 32*((scaleFactor z*lower z*upper z)^2)) (Q n) (N n)) (69/100) := by
  let _ : Nonempty Digits.Uni.Cov.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Cov.Gamma.row 32
  · exact Cov.Gamma.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := Digits.Uni.Cov.Gamma.bound ⟨H.band.1,H.band.2.le⟩
    change 32 * weighted q (Digits.Uni.Cov.data.sol q) Digits.Uni.Cov.Gamma.row ≤ _
    rw [Digits.Uni.Cov.Gamma.factor] at hb
    simp at hb
    linarith only [hb]

theorem Approach.cross (H : Approach Q N q) :
    Within (fun n => costAt Cov.model Input.cross
      (fun z => 16*((scaleFactor z*lower z*upper z)^2)) (Q n) (N n)) (31/100) := by
  let _ : Nonempty Digits.Uni.Cov.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Cov.Cross.row 16
  · exact Cov.Cross.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := Digits.Uni.Cov.Cross.bound ⟨H.band.1,H.band.2.le⟩
    change 16 * weighted q (Digits.Uni.Cov.data.sol q) Digits.Uni.Cov.Cross.row ≤ _
    rw [Digits.Uni.Cov.Cross.factor] at hb
    simp at hb
    linarith only [hb]

theorem Approach.diffSq (H : Approach Q N q) :
    Within (fun n => costAt Cov.model Input.diffSq
      (fun z => 32*((scaleFactor z*lower z*upper z)^2)) (Q n) (N n)) (63/100) := by
  let _ : Nonempty Digits.Uni.Cov.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Cov.Difference.row 32
  · exact Cov.Difference.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := Digits.Uni.Cov.Difference.bound ⟨H.band.1,H.band.2.le⟩
    change 32 * weighted q (Digits.Uni.Cov.data.sol q) Digits.Uni.Cov.Difference.row ≤ _
    rw [Digits.Uni.Cov.Difference.factor] at hb
    simp at hb
    linarith only [hb]

theorem Approach.trace2 (H : Approach Q N q) :
    Within (fun n => costAt Cov.model Input.trace2
      (fun z => 2*(lower z*upper z)) (Q n) (N n)) (7/4) := by
  let _ : Nonempty Digits.Uni.Cov.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Cov.Trace.row 1
  · exact Cov.Trace.expansion
  · fun_prop
  · have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := Digits.Uni.Cov.Trace.bound ⟨H.band.1,H.band.2.le⟩
    change 1 * weighted q (Digits.Uni.Cov.data.sol q) Digits.Uni.Cov.Trace.row ≤ _
    rw [Digits.Uni.Cov.Trace.factor] at hb
    simp at hb
    linarith only [hb]

theorem Approach.trace4 (H : Approach Q N q) :
    Within (fun n => costAt Cov.model Input.trace4
      (fun z => 4*((lower z*upper z)^2)) (Q n) (N n)) (9/2) := by
  let _ : Nonempty Digits.Uni.Cov.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Cov.TraceSq.row 1
  · exact Cov.TraceSq.expansion
  · fun_prop
  · have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := Digits.Uni.Cov.TraceSq.bound ⟨H.band.1,H.band.2.le⟩
    change 1 * weighted q (Digits.Uni.Cov.data.sol q) Digits.Uni.Cov.TraceSq.row ≤ _
    rw [Digits.Uni.Cov.TraceSq.factor] at hb
    simp at hb
    linarith only [hb]

#print axioms Approach.gammaSq
#print axioms Approach.cross
#print axioms Approach.diffSq
#print axioms Approach.trace2
#print axioms Approach.trace4

end Estimates

end
end Landau.Sharp.TriMoment
