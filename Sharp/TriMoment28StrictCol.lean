module
public import Sharp.TriMoment28Margin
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

theorem hot_check :
    verify ⟨2^1120,118⟩ band dummy
      (margin Digits.Uni.Ax.Hot.factor 2 5 105 Digits.Uni.Ax.Hot.poly) = true := by
  rfl

theorem Approach.hot_margin (H : Approach Q N q) :
    Within (fun n => costAt Ax.model Input.hot
      (fun z => 4*(scaleFactor z^2*lower z*upper z)) (Q n) (N n)) (2/5-(1-q)/200) := by
  let _ : Nonempty Digits.Uni.Ax.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Ax.Hot.row 4
  · exact Ax.Hot.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := inside_target (T:=Digits.Uni.Ax.data) (m:=1) (by decide)
      (by decide) (by decide) (by decide) Digits.Uni.Ax.Hot.collapse
      hot_check ⟨H.band.1,H.band.2.le⟩
    change 4 * weighted q (Digits.Uni.Ax.data.sol q) Digits.Uni.Ax.Hot.row ≤ _
    rw [Digits.Uni.Ax.Hot.factor] at hb
    simp at hb
    linarith only [hb]

theorem cold_check :
    verify ⟨2^1120,118⟩ band dummy
      (margin Digits.Uni.Side.Cold.factor 59 100 315 Digits.Uni.Side.Cold.poly) = true := by
  rfl

theorem Approach.cold_margin (H : Approach Q N q) :
    Within (fun n => costAt Side.model Input.cold
      (fun z => 4*(scaleFactor z^2*lower z*upper z)) (Q n) (N n)) (59/100-(1-q)/200) := by
  let _ : Nonempty Digits.Uni.Side.Key := ⟨.kaa⟩
  apply H.test _ _ _ Digits.Uni.Side.Cold.row 4
  · exact Side.Cold.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := inside_target (T:=Digits.Uni.Side.data) (m:=1) (by decide)
      (by decide) (by decide) (by decide) Digits.Uni.Side.Cold.collapse
      cold_check ⟨H.band.1,H.band.2.le⟩
    change 4 * weighted q (Digits.Uni.Side.data.sol q) Digits.Uni.Side.Cold.row ≤ _
    rw [Digits.Uni.Side.Cold.factor] at hb
    simp at hb
    linarith only [hb]

theorem angle_check :
    verify ⟨2^1120,118⟩ band dummy
      (margin Digits.Uni.Side.Angle.factor 5 3 14 Digits.Uni.Side.Angle.poly) = true := by
  rfl

theorem Approach.angle_margin (H : Approach Q N q) :
    Within (fun n => costAt Side.model Input.angle
      (fun z => 2*(lower z*upper z)) (Q n) (N n)) (5/3-(1-q)/200) := by
  let _ : Nonempty Digits.Uni.Side.Key := ⟨.kaa⟩
  apply H.test _ _ _ Digits.Uni.Side.Angle.row 1
  · exact Side.Angle.expansion
  · fun_prop
  · have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := inside_target (T:=Digits.Uni.Side.data) (m:=2) (by decide)
      (by decide) (by decide) (by decide) Digits.Uni.Side.Angle.collapse
      angle_check ⟨H.band.1,H.band.2.le⟩
    change 1 * weighted q (Digits.Uni.Side.data.sol q) Digits.Uni.Side.Angle.row ≤ _
    rw [Digits.Uni.Side.Angle.factor] at hb
    simp at hb
    linarith only [hb]

theorem direct_check :
    verify ⟨2^1120,118⟩ band dummy
      (margin Digits.Uni.Side.Direct.factor 89 1000 3 Digits.Uni.Side.Direct.poly) = true := by
  rfl

theorem Approach.direct_margin (H : Approach Q N q) :
    Within (fun n => costAt Side.model Input.direct
      (fun z => 1*(width z*scaleFactor z^2)) (Q n) (N n)) (89/1000-(1-q)/200) := by
  let _ : Nonempty Digits.Uni.Side.Key := ⟨.kaa⟩
  apply H.test _ _ _ Digits.Uni.Side.Direct.row 1
  · exact Side.Direct.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hwidth := H.width_pos
    positivity
  · have hb := inside_target (T:=Digits.Uni.Side.data) (m:=1) (by decide)
      (by decide) (by decide) (by decide) Digits.Uni.Side.Direct.collapse
      direct_check ⟨H.band.1,H.band.2.le⟩
    change 1 * weighted q (Digits.Uni.Side.data.sol q) Digits.Uni.Side.Direct.row ≤ _
    rw [Digits.Uni.Side.Direct.factor] at hb
    simp at hb
    linarith only [hb]

theorem fourth_check :
    verify ⟨2^1120,118⟩ band dummy
      (margin Digits.Uni.Side.Fourth.factor 3 1 35 Digits.Uni.Side.Fourth.poly) = true := by
  rfl

theorem Approach.fourth_margin (H : Approach Q N q) :
    Within (fun n => costAt Side.model Input.fourth
      (fun z => 1*(width z^2)) (Q n) (N n)) (3/1-(1-q)/200) := by
  let _ : Nonempty Digits.Uni.Side.Key := ⟨.kaa⟩
  apply H.test _ _ _ Digits.Uni.Side.Fourth.row 1
  · exact Side.Fourth.expansion
  · fun_prop
  · have hwidth := H.width_pos
    positivity
  · have hb := inside_target (T:=Digits.Uni.Side.data) (m:=1) (by decide)
      (by decide) (by decide) (by decide) Digits.Uni.Side.Fourth.collapse
      fourth_check ⟨H.band.1,H.band.2.le⟩
    change 1 * weighted q (Digits.Uni.Side.data.sol q) Digits.Uni.Side.Fourth.row ≤ _
    rw [Digits.Uni.Side.Fourth.factor] at hb
    simp at hb
    linarith only [hb]

#print axioms Approach.hot_margin
#print axioms Approach.cold_margin
#print axioms Approach.angle_margin
#print axioms Approach.direct_margin
#print axioms Approach.fourth_margin

end Estimates

end
end Landau.Sharp.TriMoment
