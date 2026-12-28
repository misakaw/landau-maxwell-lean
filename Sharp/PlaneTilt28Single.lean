module
public import Sharp.PlaneTilt28Shift
public import Sharp.ShiftActual28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace PlaneTilt

open PlaneMix PlaneAxis PlaneBox PlaneHeat

variable {x y p : ℝ}


open Landau.Dynamics Landau.Velocity.Atom
variable {ι : Type*} [Fintype ι] {A : Cloud ι 2} {j : Fin 2}

/-- The weight has mean one on every standardized cloud. -/
def share (v : Space 2) := (2+r2 v)/4

def threshold (j : Fin 2) (p x y : ℝ) (v : Space 2) :=
  r2 (Shift.off j v)/(x*((1+p)*hotWidth p y)) +
    x*(21/100-x/4)*share v

theorem average_share (hs : Standard A.start) :
    ∑ i, A.p i*share (A.z i) = 1 := by
  have h : ∑ i, A.p i*r2 (A.z i) = 2 := by
    simpa using (A.integral_start r2).symm.trans hs.total.value
  calc
    _ = (2*(∑ i, A.p i) + ∑ i, A.p i*r2 (A.z i))/4 := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by unfold share;ring
    _ = 1 := by rw [A.total,h];norm_num

theorem average_threshold (hs : Standard A.start) (hx : 0 < x)
    (hj : x*y = diffusivity A.start j) :
    ∑ i, A.p i*threshold j p x y (A.z i) = allowance p x y := by
  have he : ∑ i, A.p i * r2 (Shift.off j (A.z i)) = x*y := by
    rw [Shift.cloud_side le_rfl A hs,← hj]
    norm_num [order]
  calc
    _ = (∑ i, A.p i * r2 (Shift.off j (A.z i)))/(x*((1+p)*hotWidth p y)) +
        x*(21/100-x/4)*(∑ i, A.p i*share (A.z i)) := by
      rw [Finset.sum_div,Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by unfold threshold;ring
    _ = _ := by
      rw [he,average_share hs,mul_one,allowance,mul_div_mul_left _ _ hx.ne']

theorem average_speed (hs : Standard A.start) (ht : 0 < t) (hu : t ≤ 1/2) (j : Fin 2) :
    deriv (Shift.cloudEnergy A j t) 1 =
      ∑ k, A.p k * deriv (Shift.dilation A.start j t (A.z k)) 1 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun k _ =>
    (Shift.dilation_diff le_rfl hs ht hu j (A.z k) zero_le_one).hasDerivAt.const_mul (A.p k))
  exact h.deriv

theorem simple_witness (P : Experiment 2) (ht : 0 < t) (hs : Standard A.start)
    (hj : diffusivity A.start j ≤ 1) (hv : 3 < ScaledD (P.pathLaw A.start) t) :
    let y := diffusivity A.start j / scale t
    ∃ k : ι, threshold j (u t) (scale t) y (A.z k) <
       deriv (Shift.dilation A.start j t (A.z k)) 1 := by
  obtain ⟨hd,he⟩ := violation P ht hs hj hv
  have hu := (heading hd).1.trans cutoff_upper
  have hx := (scale_range ht).1
  rw [average_speed hs ht hu j,← average_threshold hs hx (mul_div_cancel₀ _ hx.ne' :
    scale t*(diffusivity A.start j/scale t) = diffusivity A.start j)] at he
  dsimp only
  by_contra! h
  exact he.not_ge (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (h i) (A.positive i).le)

#print axioms simple_witness

end PlaneTilt

end
end Landau.Sharp
