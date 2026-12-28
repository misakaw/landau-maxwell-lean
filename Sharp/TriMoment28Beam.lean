module
public import Sharp.TriMoment28Pricing
public import Sharp.TriMoment28PolesFour
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Rotation

open scoped Matrix
variable {N : ℕ}

def label (p r : ℝ) : TriGauss.Point := ![0,p,r]

def beam (a p r : ℝ) : TriGauss.Point := ![a,p,r]

theorem label_size (p r : ℝ) : lengthSq (label p r) = p^2+r^2 := by simp [lengthSq,label]

theorem label_vec (p r : ℝ) : label p r = p • initialVec 1 + r • initialVec 2 := by
  funext i
  fin_cases i <;> simp [label,initialVec,vec,initial,startState]

theorem beam_vec (a p r : ℝ) : beam a p r = a • initialVec 0 + label p r := by
  funext i
  fin_cases i <;> simp [label,beam,initialVec,vec,initial,startState]

theorem ray_eval (q p r : ℝ) (N : ℕ) (σ : Pattern N) :
    ray q N p r σ = sideMean (Estimates.width q) (linear q N N σ *ᵥ label p r) := by
  rw [label_vec,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul]
  unfold ray combine rayMean col sideMean
  simp only [Pi.add_apply,Pi.smul_apply,Matrix.mulVec_add,Matrix.mulVec_smul,smul_add]
  rw [smul_comm p,smul_comm r]

theorem Ready.ray_fourth (h : Ready q N) (p r : ℝ) :
    uniform (fun σ => (ray q N p r σ 0)^4) ≤ 3*((p^2+r^2)/2)^2 := by
  simpa only [ray_eval,label_size] using side_fourth h.clock h.mesh (label p r) (by rfl)

theorem Ready.ray_second (h : Ready q N) (p r : ℝ) :
    uniform (fun σ => (ray q N p r σ 0)^2) ≤ (p^2+r^2)/2 := by
  have he := (pole2_bounds ⟨h.clock.1,h.clock.2.le⟩ h.mesh (label p r) rfl N).2
  have hw := width_pos h.clock
  rw [Arc.clock_end q h.pos,label_size] at he
  simp only [ray_eval,sideMean_zero hw,div_pow,Real.sq_sqrt hw.le,uniform_div]
  rw [div_le_iff₀ hw]
  unfold sample pole2 at he
  linarith only [he]

theorem ray_transverse (hq : q ∈ Ico (1/2:ℝ) 1) (N : ℕ) (σ : Pattern N)
    (p r : ℝ) (j : Fin 3) (hj : j ≠ 0) :
    ray q N p r σ j = (linear q N N σ *ᵥ label p r) j := by
  rw [ray_eval,sideMean_other (width_pos hq) _ hj]

theorem direct_split (q p r : ℝ) (N : ℕ) (σ : Pattern N) (j : Fin 3) :
    directMotion q N p r σ j =
    combine (rayRate q N 1) (rayRate q N 2) p r σ j + ray q N p r σ j / 2 := by
  simp [directMotion,rayDirect,combine,rayRate,ray,rayMean]
  ring

end Rotation

#print axioms Rotation.Ready.ray_fourth
#print axioms Rotation.Ready.ray_second

end
end Landau.Sharp.TriMoment
