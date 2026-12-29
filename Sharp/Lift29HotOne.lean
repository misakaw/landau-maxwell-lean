module
public import Sharp.Lift29HotEstimate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace Dual
open Landau.Dynamics Landau.Velocity.Atom Landau.Angular

namespace SplitHeat
namespace Hot
open Turn
variable {d n m : ℕ} {x z M p : Space d} {f g : Scalar d} {i j k : Fin d}
  {ν : Curve d} {μ : Measure (Space d)} {t s a b T r P l c v u : ℝ}

theorem one [IsProbabilityMeasure (law f)] (hu : TagFields f)
    (h : Tails (law f)) (hd : Detect (law f)) {W : Form d}
    (hr : Represented W (law f)) (hw : Capacity (law f) W r)
    (hz : W (fun _ => 1) = 0) (hm : firstMoment (law f) k = x k) (a b : ℝ) :
    0 ≤ info f k + 2*b + b^2*(Velocity.diagonal (law f) k - (x k)^2) +
      2*a*(b*W (fun v => v k) - W (D k f)) + a^2*r := by
  let q : Space d := fun _ => b
  let p : Space d := fun _ => -b
  have hf := (offset_poly q (fun i => p i*x i)).smooth.sub hu.smooth
  have hh := smooth_square (f:=Dual.adjusted f q p x) h hd hr hw hf
    (h.adjusted_lp hu _ _ _) k a
  have hs (c : ℝ) : W (fun _ => c) = 0 := by
    simpa only [mul_one,hz,mul_zero] using form_mul W c (fun _ => 1)
  have he : D k (Dual.adjusted f q p x) =
      (fun v => q k*v k + p k*x k) - D k f := by
    funext v
    unfold Dual.adjusted
    rw [D_sub k v (offset_poly _ _).smooth hu.smooth,offset_D]
    rfl
  rw [adjusted_second hu q p k hm,he,map_sub,form_add,form_mul,hs,add_zero] at hh
  unfold q p at hh
  linarith only [hh]

variable [NeZero d] {ι : Type*} [Fintype ι] {B : Cloud ι d} {A : Scheme d}
    {G : Profile} {C L : ℝ → ℝ} {W V : ι → ℝ → Form d}


theorem per_label (hW : Laws W B k T) (hd : 2 ≤ d) (hs : Standard B.start) (ht : 0 < T)
    {w : ι → Scalar d} (hu : TagLogs B T w) (i : ι) (a b : ℝ) :
    0 ≤ info (w i) k + 2*b + b^2*(Velocity.diagonal (tagFlow B i T) k - (center B T i k)^2) +
      2*a*(b*W i T (fun v => v k) - W i T (D k (w i))) + a^2*(T*(transverse k (B.z i)/2)) := by
  have hr := rich hd hs
  have hy := CommonLinear.prescribed_law hd hs (dirac_second (B.z i)) zero_lt_one
  have hp : IsProbabilityMeasure (tagFlow B i T) := hy.prob _ ht.le
  have : IsProbabilityMeasure (law (w i)) := (hu i).2 ▸ hp
  have hx : Tails (law (w i)) := (hu i).2 ▸ hr.tail _ T ht
  have hc : Detect (law (w i)) := (hu i).2 ▸ hr.detect _ T ht
  have hw : Capacity (tagFlow B i T) (W i T) (T*varianceRate (arm k (B.z i))) :=
    (hW i).capacity T ⟨ht,le_rfl⟩
  have hz : varianceRate (arm k (B.z i)) = transverse k (B.z i)/2 := by
    rw [varianceRate,arm_norm,transverse]
    ring
  have he := (hW i).terminal
  have hm := center_mean hd hs ht.le i k
  rw [hz] at hw
  rw [(hu i).2] at he hw hm ⊢
  exact one (hu i).1 hx hc he hw ((hW i).eqn.centered ⟨ht.le,le_rfl⟩) hm a b

#print axioms per_label

end Hot
end SplitHeat
end Dual
end
end Landau.Sharp
