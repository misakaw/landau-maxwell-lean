module
public import Sharp.TriMoment28Mesh
public import Sharp.TriMoment28Rule
public import Sharp.TriMoment28Input
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

namespace Estimates

/-- The terminal clock can move with the number of steps. -/
structure Approach (Q : ℕ → ℝ) (N : ℕ → ℕ) (q : ℝ) : Prop where
  mesh : Tendsto N atTop atTop
  range : ∀ᶠ n in atTop, Q n ∈ Icc (1/2:ℝ) 1
  limit : Tendsto Q atTop (𝓝 q)
  band : q ∈ Ico (76/77:ℝ) 1

variable {Q : ℕ → ℝ} {N : ℕ → ℕ}

theorem tendsto_weighted {m : ℕ → ι → ℝ} {v : ι → ℝ}
    (hp : Tendsto Q atTop (𝓝 q)) (hm : Tendsto m atTop (𝓝 v)) (r : Row ι) :
    Tendsto (fun n => weighted (Q n) (m n) r) atTop (𝓝 (weighted q v r)) := by
  induction r with
  | nil => exact tendsto_const_nhds
  | cons p xs ih =>
    obtain ⟨a,j,i⟩ := p
    exact ((tendsto_const_nhds.mul (hp.pow j)).mul (tendsto_pi_nhds.mp hm i)).add ih

def Within (f : ℕ → ℝ) (a : ℝ) := ∃ v, v ≤ a ∧ Tendsto f atTop (𝓝 v)

def costAt (M : Model ι) (E : Input ℝ → ℝ) (D : ℝ → ℝ) (q : ℝ) (N : ℕ) :=
  atEnd Rotation.rule M q N (fun w => E (realAt q (lift w))) / D q

theorem Approach.test [Fintype ι] [Nonempty ι] (H : Approach Q N q) (M : Model ι)
    (E : Input ℝ → ℝ) (D : ℝ → ℝ) (r : Row ι) (a c : ℝ)
    (he : ∀ z w, E (realAt z w) = a * weighted z (features M.indices w) r)
    (hd : Continuous D) (hp : 0 < D q)
    (hb : a * weighted q (M.table.sol q) r ≤ c*D q) :
    Within (fun n => costAt M E D (Q n) (N n)) c := by
  refine ⟨_,(div_le_iff₀ hp).mpr hb,?_⟩
  have hw := tendsto_weighted H.limit (convergence_end Rotation.rule M H.mesh H.range H.limit) r
  have ht := (hw.const_mul a).div ((hd.tendsto q).comp H.limit) hp.ne'
  exact ht.congr' (Eventually.of_forall fun n => by
    simp only [costAt,he,Average.scale,Average.row_expect]
    rfl)

end Estimates

end
end Landau.Sharp.TriMoment
