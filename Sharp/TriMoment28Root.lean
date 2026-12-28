module
public import Sharp.TriMoment28Den
public import Sharp.TriMoment28Grid
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

open Arc (Speed)
open Estimates

namespace Rotation

/-- Inverse of the physical width parameter. -/
def root (u : ℝ) := Real.sqrt (Real.sqrt (1-u))

variable {u : ℝ}

theorem root_pow (hu : u ≤ 1) : root u ^ 4 = 1-u := by
  rw [root,show 4 = 2*2 by norm_num,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),
    Real.sq_sqrt (sub_nonneg.mpr hu)]

theorem width_root (hu : u ≤ 1) : Estimates.width (root u) = u := by
  rw [Estimates.width,root_pow hu]
  ring

theorem root_band (hu : u ∈ Ioc (0:ℝ) (77/1521)) : root u ∈ Ico (76/77:ℝ) 1 := by
  have hn : 0 ≤ root u := Real.sqrt_nonneg _
  have he := root_pow (show u ≤ 1 by linarith only [hu.2])
  constructor
  · by_contra! hlt
    linarith only [he,hu.2,pow_le_pow_left₀ hn hlt.le 4]
  · by_contra! hge
    linarith only [he,hu.1,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hge 4]

theorem velocity_pos (hu : u ∈ Ioc (0:ℝ) (77/1521)) : 0 < velocity (root u) := by
  have hr := root_band hu
  have hp : 0 < root u := by linarith only [hr.1]
  exact mul_pos (by positivity) (sub_pos.mpr hr.2)

theorem grid_root (hu : u ∈ Ioc (0:ℝ) (77/1521)) :
    Grid u (velocity (root u)) root := by
  have hr := root_band hu
  have hp : 0 < root u := by linarith only [hr.1]
  have hx := velocity_pos hu
  have hw : 0 < 1-u := by linarith only [hu.2]
  have hy := Real.sqrt_pos.mpr hw
  refine ⟨⟨by linarith only [hr.1],hr.2⟩,?_⟩
  apply ((((Speed.const 1).sub (Speed.self hx.ne')).sqrt hw.ne').sqrt hy.ne').change
  have h₀ : Real.sqrt (1-u) = root u^2 := (Real.sq_sqrt hy.le).symm
  change (0-velocity (root u))/(2*Real.sqrt (1-u))/(2*root u) = _
  rw [h₀,velocity]
  field_simp
  ring

theorem root_continuous : Continuous root :=
  (continuous_const.sub continuous_id).sqrt.sqrt

theorem approach {N : ℕ → ℕ} {U : ℕ → ℝ}
    (hn : Tendsto N atTop atTop) (hr : ∀ᶠ n in atTop, U n ∈ Ioc (0:ℝ) (77/1521))
    (hv : Tendsto U atTop (𝓝 u)) (hu : u ∈ Ioc (0:ℝ) (77/1521)) :
    Approach (fun n => root (U n)) N (root u) :=
  ⟨hn,hr.mono (fun _ h => (grid_root h).domain),
    (root_continuous.tendsto _).comp hv,root_band hu⟩

end Rotation

#print axioms Rotation.grid_root
#print axioms Rotation.approach

end
end Landau.Sharp.TriMoment
