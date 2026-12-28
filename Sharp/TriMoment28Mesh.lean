module
public import Sharp.TriMoment28Convergence
public import Sharp.Arc28Clock
@[expose] public section
namespace Landau.Sharp.TriMoment
noncomputable section
open Digits.Uni
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

open Set Filter Topology
variable {h q c : ℝ} {ι : Type}

open Arc (clock lost clock_start clock_range lost_range clock_end)
variable (J : Scheme) (M : Model ι) {N : ℕ}

def process (q : ℝ) (N : ℕ) : ℕ → Average
  | 0 => Average.start M.seed
  | i+1 => (process q N i).next J M.mode (clock q N i) (lost q N i) (sine (lost q N i))

def atEnd (q : ℝ) (N : ℕ) := process J M q N N

theorem lost_le (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) :
    lost q N i ∈ Icc (0:ℝ) 1 := by
  have hl := lost_range hq hN i
  exact ⟨hl.1,hl.2.trans (mesh_le hN)⟩

theorem process_chain (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) :
    Chain J M N (process J M q N) (clock q N) := by
  refine ⟨hN,rfl,clock_start hq hN,?_⟩
  intro i _
  have hc := clock_range hq hN i
  exact ⟨⟨hc.1.le,hc.2⟩,_,lost_range hq hN i,_,sine_sq (lost_le hq hN i),Arc.clock_step hq hN i,rfl⟩

theorem convergence_end [Fintype ι] [Nonempty ι] {Q : ℕ → ℝ} {N : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hr : ∀ᶠ n in atTop, Q n ∈ Icc (1/2:ℝ) 1) (hq : Tendsto Q atTop (𝓝 q)) :
    Tendsto (fun n => (atEnd J M (Q n) (N n)).moments M) atTop (𝓝 (M.table.sol q)) := by
  have hp : ∀ᶠ n in atTop, 0 < N n := hn.eventually (eventually_gt_atTop 0)
  apply convergence J M (Q:=fun n => clock (Q n) (N n)) (P:=fun n => process J M (Q n) (N n)) hn
  · filter_upwards [hr,hp] with i hi hp'
    exact process_chain J M hi hp'
  exact hq.congr' (hp.mono fun n hn => (clock_end _ hn).symm)

#print axioms convergence_end

end
end Landau.Sharp.TriMoment
