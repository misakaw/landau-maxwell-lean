module
public import Sharp.TriPulse28Domain
public import Sharp.Pulse28Mesh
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

def instant (q : ℝ) := -2*Real.log q

def stepTime (q : ℝ) (N i : ℕ) := instant (clock q N i)

theorem stepRange (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (hi : i ≤ N) :
    stepTime q N i ∈ Icc 0 (instant q) := by
  have he := Pulse.time_band hq hn hi
  simp only [Arc.clockTime,mem_Icc] at he
  unfold stepTime instant
  constructor <;> linarith

theorem stepNext (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (i : ℕ) :
    stepTime q N (i+1) = stepTime q N i + instant (1-lost q N i) := by
  rw [stepTime,stepTime,Arc.clock_step hq hn i,instant,instant,instant,
    Real.log_mul (clock_range hq hn i).1.ne' (Pulse.clock_positive hq hn i).ne']
  ring

theorem stepRoot (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) (i : ℕ) :
    Real.exp (-stepTime q N i/2) = clock q N i := by
  rw [stepTime,instant,show -(-2*Real.log (clock q N i))/2 = Real.log (clock q N i) by ring,
    Real.exp_log (clock_range hq hn i).1]

theorem stepFirst (hq : q ∈ Icc (1/2:ℝ) 1) (hn : 0 < N) : stepTime q N 0 = 0 := by
  rw [stepTime,clock_start hq hn,instant,Real.log_one,mul_zero]

theorem stepLast (q : ℝ) (hn : 0 < N) : stepTime q N N = instant q := by
  rw [stepTime,clock_end q hn]

theorem tilt_disk {R : ℝ} {k : V} (hk : k ∈ disk R) (θ : ℝ) : tilt θ k ∈ disk R :=
  (tilt_r2 θ k).le.trans hk

theorem hot_disk {R : ℝ} {k : V} (hk : k ∈ disk R)
    (hh : h ∈ Icc (0:ℝ) 1) (j b : Bool) : hot j b h k ∈ disk R := by
  have hρ : rho h ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hh.2) (sub_le_self _ hh.1)
  change r2 _ ≤ R
  rw [hot_r2 j b hh]
  exact (mul_le_of_le_one_left (r2_nonneg k)
    (pow_le_one₀ (show 0 ≤ rho h from sq_nonneg _) hρ)).trans hk

#print axioms stepRange
#print axioms hot_disk

end TriPulse
end
end Landau.Sharp
