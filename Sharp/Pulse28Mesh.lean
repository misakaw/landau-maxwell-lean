module
public import Sharp.Pulse28Jump
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Pulse

open Landau.Dynamics Landau.Velocity.Atom AngleLaw28

variable {p z x y u δ τ R : ℝ} {k X : Space 2}

open Arc
variable {q : ℝ} {N : ℕ}

theorem clock_positive (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) :
    0 < 1-lost q N i := by
  have hh := (clock_range hq hN (i+1)).1
  rw [Arc.clock_step hq hN i] at hh
  exact pos_of_mul_pos_right hh (clock_range hq hN i).1.le

theorem step_nonneg (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) :
    0 ≤ clockTime q N (i+1)-clockTime q N i := by
  rw [clockTime_step hq hN i,neg_nonneg]
  exact Real.log_nonpos (clock_positive hq hN i).le
    (sub_le_self _ (lost_le hq hN i).1)

theorem time_band (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) {i : ℕ} (hi : i ≤ N) :
    clockTime q N i ∈ Icc 0 (-Real.log q) := by
  have hm := monotone_nat_of_le_succ (f:=clockTime q N) fun i => sub_nonneg.mp (step_nonneg hq hN i)
  rw [← clockTime_end q hN,← clockTime_start hq hN]
  exact ⟨hm (Nat.zero_le _),hm hi⟩

theorem clock_data (hq : q ∈ Icc (1/2:ℝ) 1) (hN : 0 < N) (i : ℕ) (δ : ℝ)
    (φ : Space 2 → ℂ) :
    fourierStep (arcFourierData q δ N i).1 (arcFourierData q δ N i).2 φ =
      jump δ (clockTime q N i) (clockTime q N (i+1)-clockTime q N i) φ := by
  have hs : speed (clockTime q N (i+1)-clockTime q N i) = 1-lost q N i := by
    rw [speed,clockTime_step hq hN i,neg_neg,Real.exp_log (clock_positive hq hN i)]
  have ht : Real.exp (-8*clockTime q N i) = clock q N i^8 := by
    rw [clockTime,neg_mul_neg,show (8:ℝ) = ↑(8:ℕ) by norm_num,Real.exp_natCast_mul,
      Real.exp_log (clock_range hq hN i).1]
  rw [jump,hs,ht]
  rfl

def Consistent (F : ℝ → Space 2 → ℂ) (δ T R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
    ∀ t ∈ Icc 0 T, ∀ h ∈ Ico (0:ℝ) η, t+h ≤ T → ∀ k, frequencyEnergy k ≤ R →
      ‖jump δ t h (F t) k-F (t+h) k‖ ≤ ε*h

theorem mesh {F : ℝ → Space 2 → ℂ} (hq : q ∈ Icc (1/2:ℝ) 1)
    (hc : Consistent F δ (-Real.log q) R) :
    UniformArcFourierConsistency F q δ R := by
  intro ε hε
  obtain ⟨η,hη,hh⟩ := hc ε hε
  refine ⟨η,hη,?_⟩
  intro N hN i hi k hk hs
  have hn : 0 < N := by omega
  have ht := time_band hq hn (i:=i+1) hi
  have had : clockTime q N i + (clockTime q N (i+1)-clockTime q N i) = clockTime q N (i+1) := by ring
  have hj := hh _ (time_band hq hn hi.le) _ ⟨step_nonneg hq hn i,hs⟩
    (by rw [had]; exact ht.2) k hk
  rw [clock_data hq hn]
  rwa [had] at hj

#print axioms clock_data
#print axioms mesh

end Pulse

end
end Landau.Sharp
