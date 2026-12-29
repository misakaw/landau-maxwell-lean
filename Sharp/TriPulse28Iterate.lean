module
public import Sharp.TriPulse28Contract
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

variable {R e : ℝ} {F : ℝ → V → ℂ} {X : V}

theorem accumulated (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N)
    (hd : δ ∈ Icc (0:ℝ) (1/200)) (he : |η| ≤ δ/2)
    (h₀ : ∀ k, F 0 k = TriLaw.wave k X) (hm : MeshError q δ η R e N F)
    (i : ℕ) (hi : i ≤ N) (θ : ℝ) (k : V) (hk : k ∈ disk R) :
    ‖tree q δ η N i X θ k - F (stepTime q N i) (tilt θ k)‖ ≤ i * (e/N) := by
  induction i generalizing θ k with
  | zero =>
    rw [tree_start hq hn,stepFirst hq hn,h₀,sub_self,norm_zero,Nat.cast_zero,zero_mul]
  | succ i ih =>
    let G := fun a v => F (stepTime q N i) (tilt a v)
    have hu := backward_bound (F:=tree q δ η N i X) (G:=G)
      (clock_range hq hn i) (lost_le hq hn i) hd he
      (fun a l hl => ih (by omega) a l hl) θ k hk
    have hv : backward δ η (clock q N i) (lost q N i) G θ k =
        jump δ η (clock q N i) (lost q N i) θ k (F (stepTime q N i)) := rfl
    rw [hv] at hu
    rw [tree_step hq hn,Nat.cast_succ,add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hu (hm i hi θ k hk))

theorem tree_limit (hq : q ∈ Icc (1/2:ℝ) 1)
    (hd : δ ∈ Icc (0:ℝ) (1/200)) (he : |η| ≤ δ/2)
    (h₀ : ∀ k, F 0 k = TriLaw.wave k X) (hc : Consistency δ η (instant q) R F)
    (k : V) (hk : k ∈ disk R) :
    Tendsto (fun N => tree q δ η N N X 0 k) atTop (𝓝 (F (instant q) k)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℕ),mesh_error hq hc (half_pos hε)] with N hn hm
  have hu := accumulated hq hn hd he h₀ hm N le_rfl 0 k hk
  have ht : tilt 0 k = k := by rw [tilt,cold_zero,Matrix.transpose_one,Matrix.one_mulVec]
  rw [ht,stepLast q hn,mul_div_cancel₀ _ (by positivity : (N:ℝ) ≠ 0)] at hu
  rw [dist_eq_norm]
  exact hu.trans_lt (half_lt_self hε)

#print axioms accumulated
#print axioms tree_limit

end TriPulse
end
end Landau.Sharp
