module

public import Landau.Jets

@[expose] public section

/-! Closure of joint continuity under the velocity operators. -/

namespace Landau.Velocity
open MeasureTheory Set Filter Topology Angular
open scoped ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

variable {d : ℕ} {A : Set ℝ} {U V : Path d} {M : ℝ → Fin d → ℝ}
  {W : ℝ → Channel d → ℝ}

namespace Joint

theorem congr (h : Joint A U) (he : ∀ t ∈ A, ∀ x, U t x = V t x) :
    Joint A V := fun n => (h n).congr he

theorem const (c : ℝ) : Joint A (fun _ (_ : Space d) => c) := fixed contDiff_const

theorem coord (i : Fin d) : Joint A (fun _ (x : Space d) => x i) :=
  fixed (contDiff_apply ℝ (fun _ : Fin d => ℝ) i)

theorem sub (h : Joint A U) (k : Joint A V) :
    Joint A (fun t x => U t x - V t x) :=
  (h.add ((const (-1)).mul k)).congr fun _ _ _ => by ring

theorem scale (c : ℝ) (h : Joint A U) :
    Joint A (fun t x => c*U t x) := (const c).mul h

theorem sq (h : Joint A U) :
    Joint A (fun t x => U t x ^ 2) := (h.mul h).congr fun _ _ _ => (pow_two _).symm

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Path d}
    (hF : ∀ i ∈ s, Joint A (F i)) : Joint A (fun t x => ∑ i ∈ s, F i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem sum_all {ι : Type*} [Fintype ι] {F : ι → Path d} (hF : ∀ i, Joint A (F i)) :
    Joint A (fun t x => ∑ i, F i t x) := sum _ fun i _ => hF i

theorem half_sum {F : Fin d → Fin d → Path d} (hF : ∀ i j, Joint A (F i j)) :
    Joint A (fun t x => half (fun i j => F i j t x)) := by
  refine ((sum_all fun i => sum_all (hF i)).scale (1/2)).congr fun t _ x => ?_
  unfold half
  ring

theorem spin (h : Joint A U) (i j : Fin d) :
    Joint A (fun t => rot i j (U t)) :=
  ((coord i).mul (h.partialD j)).sub ((coord j).mul (h.partialD i))

theorem action (h : Joint A U) (c : Channel d) :
    Joint A (fun t => X c (U t)) := by
  rcases c with i|⟨i,j⟩
  · exact h.partialD i
  · exact h.spin i j

theorem euler_cont (h : Joint A U) : Joint A (fun t => euler (U t)) :=
  sum_all fun i => (coord i).mul (h.partialD i)

theorem laplace_cont (h : Joint A U) (hw : ∀ c, ContinuousOn (fun t => W t c) A) :
    Joint A (fun t => laplace (W t) (U t)) :=
  sum_all fun c => (time (hw c)).mul ((h.action c).action c)

theorem carre_cont (h : Joint A U) (k : Joint A V) (hw : ∀ c, ContinuousOn (fun t => W t c) A) :
    Joint A (fun t => carré (W t) (U t) (V t)) :=
  sum_all fun c => (time (hw c)).mul ((h.action c).mul (k.action c))

theorem generator_cont (h : Joint A U) (hw : ∀ c, ContinuousOn (fun t => W t c) A) :
    Joint A (fun t => generator (W t) (U t)) :=
  ((h.laplace_cont hw).add (h.scale d)).add h.euler_cont

theorem logRate_cont (h : Joint A U) (hw : ∀ c, ContinuousOn (fun t => W t c) A) :
    Joint A (fun t => logRate (W t) (U t)) :=
  (((h.laplace_cont hw).add (h.carre_cont h hw)).add (const d)).add h.euler_cont

theorem fderiv_cont (h : Joint A U) :
    ContinuousOn (fun z : Phase d => fderiv ℝ (U z.1) z.2) (A ×ˢ univ) := by
  rw [continuousOn_clm_apply]
  intro v
  simp_rw [fderiv_apply_sum]
  exact (sum_all fun i => (h.partialD i).scale (v i)).cont

end Joint

theorem fieldWeights_cont (hm : ∀ i, ContinuousOn (fun t => M t i) A) (c : Channel d) :
    ContinuousOn (fun t => fieldWeights M t c) A := by
  rcases c with i|⟨i,j⟩
  · exact hm i
  · exact continuousOn_const

theorem driftRate_cont (hm : ∀ i, ContinuousOn (fun t => M t i) A) (k : Fin d) :
    ContinuousOn (fun t => driftRate (M t) (order d) k) A :=
  (continuousOn_const.mul (continuousOn_const.sub (hm k))).div_const _

theorem slide_cont (hm : ∀ i, ContinuousOn (fun t => M t i) A) (c : Channel d) :
    ContinuousOn (fun t => slide (driftRate (M t) (order d)) c) A := by
  rcases c with i|⟨i,j⟩
  · exact driftRate_cont hm i
  · exact continuousOn_const

namespace NormalizedWeak
variable {ν : Curve d} (h : NormalizedWeak ν)
include h

theorem joint_average (r : ℝ) {f : Space d → ℝ} (hf : GaussTerm f) :
    Joint (Ici 0) (fun t => average (ν t) r f) := by
  intro n
  induction n generalizing f with
  | zero =>
    refine ⟨fun t ht => ?_,h.continuous_average r hf⟩
    let _ := h.finite t ht
    exact hf.smooth_average _ _
  | succ n ih =>
    refine ⟨ih hf,fun i => (ih (hf.partialD i)).congr ?_⟩
    intro t ht x
    let _ := h.finite t ht
    exact congrFun (hf.D_average i r (ν t)).symm x

theorem joint_density (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Joint (Ici 0) (flowDensity ν r s) := h.joint_average r (GaussTerm.normal hs)

theorem joint_log (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Joint (Ici 0) (flowLog ν r s) := by
  apply (h.joint_density r hs).log
  intro t ht x
  let _ := (h.normal t ht).prob
  exact (mix_pos x r (ν t) hs).ne'

end NormalizedWeak
end
end Landau.Velocity
