module
public import Sharp.TriMoment28Den
public import Sharp.TriMoment28TestHot
public import Sharp.TriMoment28TestCold
public import Sharp.TriMoment28Ax
public import Sharp.TriMoment28Side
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

@[simp] theorem scale_eval (q : ℝ) : (Uni.scale Term.X).eval q 0 = width q := by
  simp [Uni.scale,width]
  change ((1:ℕ):ℝ) = 1
  norm_num
@[simp] theorem low_eval (q : ℝ) : (Uni.low Term.X).eval q 0 = lower q := by
  simp [Uni.low,lower]
@[simp] theorem high_eval (q : ℝ) : (Uni.high Term.X).eval q 0 = upper q := by
  simp [Uni.high,upper]
@[simp] theorem den_eval (q : ℝ) : (Uni.den Term.X).eval q 0 = scaleFactor q := by
  have ha : Term.eval q 0 8 = 8 := by change ((8:ℕ):ℝ) = 8; norm_num
  have hb : Term.eval q 0 4 = 4 := by change ((4:ℕ):ℝ) = 4; norm_num
  have hc : Term.eval q 0 1 = 1 := by change ((1:ℕ):ℝ) = 1; norm_num
  simp [Uni.den,Uni.clock,scaleFactor,velocity,ha,hb,hc]

theorem Approach.hot (H : Approach Q N q) :
    Within (fun n => costAt Ax.model Input.hot
      (fun z => 4*(scaleFactor z^2*lower z*upper z)) (Q n) (N n)) (2/5) := by
  let _ : Nonempty Digits.Uni.Ax.Key := ⟨.k1⟩
  apply H.test _ _ _ Digits.Uni.Ax.Hot.row 4
  · exact Ax.Hot.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := Digits.Uni.Ax.Hot.bound ⟨H.band.1,H.band.2.le⟩
    change 4 * weighted q (Digits.Uni.Ax.data.sol q) Digits.Uni.Ax.Hot.row ≤ _
    rw [Digits.Uni.Ax.Hot.factor] at hb
    simp at hb
    linarith only [hb]

theorem Approach.cold (H : Approach Q N q) :
    Within (fun n => costAt Side.model Input.cold
      (fun z => 4*(scaleFactor z^2*lower z*upper z)) (Q n) (N n)) (59/100) := by
  let _ : Nonempty Digits.Uni.Side.Key := ⟨.kaa⟩
  apply H.test _ _ _ Digits.Uni.Side.Cold.row 4
  · exact Side.Cold.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := Digits.Uni.Side.Cold.bound ⟨H.band.1,H.band.2.le⟩
    change 4 * weighted q (Digits.Uni.Side.data.sol q) Digits.Uni.Side.Cold.row ≤ _
    rw [Digits.Uni.Side.Cold.factor] at hb
    simp at hb
    linarith only [hb]

theorem Approach.angle (H : Approach Q N q) :
    Within (fun n => costAt Side.model Input.angle
      (fun z => 2*(lower z*upper z)) (Q n) (N n)) (5/3) := by
  let _ : Nonempty Digits.Uni.Side.Key := ⟨.kaa⟩
  apply H.test _ _ _ Digits.Uni.Side.Angle.row 1
  · exact Side.Angle.expansion
  · fun_prop
  · have hlower := H.low_pos
    have hupper := H.high_pos
    positivity
  · have hb := Digits.Uni.Side.Angle.bound ⟨H.band.1,H.band.2.le⟩
    change 1 * weighted q (Digits.Uni.Side.data.sol q) Digits.Uni.Side.Angle.row ≤ _
    rw [Digits.Uni.Side.Angle.factor] at hb
    simp at hb
    linarith only [hb]

theorem Approach.direct (H : Approach Q N q) :
    Within (fun n => costAt Side.model Input.direct
      (fun z => 1*(width z*scaleFactor z^2)) (Q n) (N n)) (89/1000) := by
  let _ : Nonempty Digits.Uni.Side.Key := ⟨.kaa⟩
  apply H.test _ _ _ Digits.Uni.Side.Direct.row 1
  · exact Side.Direct.expansion
  · fun_prop
  · have hscaleFactor := H.scale_pos
    have hwidth := H.width_pos
    positivity
  · have hb := Digits.Uni.Side.Direct.bound ⟨H.band.1,H.band.2.le⟩
    change 1 * weighted q (Digits.Uni.Side.data.sol q) Digits.Uni.Side.Direct.row ≤ _
    rw [Digits.Uni.Side.Direct.factor] at hb
    simp at hb
    linarith only [hb]

theorem Approach.fourth (H : Approach Q N q) :
    Within (fun n => costAt Side.model Input.fourth
      (fun z => 1*(width z^2)) (Q n) (N n)) (3/1) := by
  let _ : Nonempty Digits.Uni.Side.Key := ⟨.kaa⟩
  apply H.test _ _ _ Digits.Uni.Side.Fourth.row 1
  · exact Side.Fourth.expansion
  · fun_prop
  · have hwidth := H.width_pos
    positivity
  · have hb := Digits.Uni.Side.Fourth.bound ⟨H.band.1,H.band.2.le⟩
    change 1 * weighted q (Digits.Uni.Side.data.sol q) Digits.Uni.Side.Fourth.row ≤ _
    rw [Digits.Uni.Side.Fourth.factor] at hb
    simp at hb
    linarith only [hb]

#print axioms Approach.hot
#print axioms Approach.cold
#print axioms Approach.angle
#print axioms Approach.direct
#print axioms Approach.fourth

end Estimates

end
end Landau.Sharp.TriMoment
