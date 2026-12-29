module
public import Sharp.TriPulse28Bell
public import Sharp.TriPulse28Mesh
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped Matrix ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096

namespace TriPulse
open Landau.Velocity.Atom Landau.Dynamics

variable {h q δ η t θ : ℝ}

open TriMoment TriMoment.Rotation
open HighLaw28 (phase angularFrequency)

open Arc (clock lost clock_start clock_end clock_range lost_range)
open TriMoment.Angular (jumps spin)
variable {N i : ℕ}

variable {R e : ℝ} {F G : ℝ → V → ℂ}

theorem half_diff {f g : Bool → ℂ} (hd : ∀ b, ‖f b - g b‖ ≤ e) :
    ‖half f - half g‖ ≤ e := by
  rw [show half f - half g = half (fun b => f b - g b) by unfold half;ring]
  exact half_norm hd

theorem backward_bound (hq : q ∈ Ioc (0:ℝ) 1) (hh : h ∈ Icc (0:ℝ) 1)
    (hd : δ ∈ Icc (0:ℝ) (1/200)) (he : |η| ≤ δ/2)
    (hf : ∀ θ, ∀ k ∈ disk R, ‖F θ k - G θ k‖ ≤ e) (θ : ℝ) (k : V) (hk : k ∈ disk R) :
    ‖backward δ η q h F θ k - backward δ η q h G θ k‖ ≤ e := by
  have hu : ‖(dampFactor δ η q h (tilt θ k):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,dampFactor,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (noise_nonpos hq hh hd he _)
  rw [backward,backward,← mul_sub,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hu).trans ?_
  exact half_diff fun j => half_diff fun b => half_diff fun _ =>
    hf _ _ (hot_disk hk hh j b)

def Consistency (δ η T R : ℝ) (F : ℝ → V → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧
    ∀ t ∈ Icc 0 T, ∀ h ∈ Ico (0:ℝ) r, t + instant (1-h) ≤ T →
      ∀ θ, ∀ k ∈ disk R,
        ‖jump δ η (Real.exp (-t/2)) h θ k (F t) -
          F (t + instant (1-h)) (tilt θ k)‖ ≤ h*ε

def MeshError (q δ η R ε : ℝ) (N : ℕ) (F : ℝ → V → ℂ) : Prop :=
  ∀ i : ℕ, i < N → ∀ θ, ∀ k ∈ disk R,
    ‖jump δ η (clock q N i) (lost q N i) θ k (F (stepTime q N i)) -
      F (stepTime q N (i+1)) (tilt θ k)‖ ≤ ε / N

theorem mesh_error (hq : q ∈ Icc (1/2:ℝ) 1)
    (hc : Consistency δ η (instant q) R F) (he : 0 < e) :
    ∀ᶠ N in atTop, MeshError q δ η R e N F := by
  obtain ⟨r,hr,hu⟩ := hc e he
  have ht : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [eventually_gt_atTop (0:ℕ), ht.eventually (gt_mem_nhds hr)] with N hn hs
  intro i hi θ k hk
  have hl := lost_range hq hn i
  have hu' := hu _ (stepRange hq hn hi.le) _ ⟨hl.1,hl.2.trans_lt hs⟩
    (by rw [← stepNext hq hn]; exact (stepRange hq hn hi).2) θ k hk
  rw [stepRoot hq hn,← stepNext hq hn] at hu'
  exact hu'.trans ((mul_le_mul_of_nonneg_right hl.2 he.le).trans_eq (by ring))

#print axioms backward_bound
#print axioms mesh_error

end TriPulse
end
end Landau.Sharp
