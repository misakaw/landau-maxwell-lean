module
public import Sharp.AtomicWindow
public import Sharp.KernelDual
public import Sharp.FiniteWalk
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} [NeZero d] {μ : Measure (Space d)} {t δ : ℝ}

def WalkBound (μ : Measure (Space d)) (t C : ℝ) : Prop :=
  ∀ F G : Channel d → BTest d, (∀ c, KernelPair c (F c) (G c)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in refineNat,
      walkValue μ t (payoff (prescribed μ t) F G) n ≤ (d:ℝ)+C/(Real.exp (2*t)-1)+ε

theorem walk_iff (E : Experiment d) (hd : 2 ≤ d) (hs : Standard μ)
    (ht : 0 < t) (C : ℝ) :
    ScaledD (E.pathLaw μ) t ≤ C ↔ WalkBound μ t C := by
  have := hs.prob
  obtain ⟨hv,he⟩ := E.velocity_solution hs hd
  have h := kernel_iff hv ht ((d:ℝ)+C/(Real.exp (2*t)-1))
  rw [he] at h
  have hp : 0 < Real.exp (2*t)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  have hw : ScaledD (E.pathLaw μ) t ≤ C ↔ KernelBound (E.pathLaw μ t)
      (prescribed μ t) ((d:ℝ)+C/(Real.exp (2*t)-1)) := by
    rw [← h,ScaledD,mul_comm,← le_div_iff₀ hp]
    constructor <;> intro ha <;> linarith
  rw [hw]
  constructor
  · intro hk F G hg ε hε
    exact ((walk_limit E (μ := μ) t (payoff (prescribed μ t) F G)).eventually
      (gt_mem_nhds (lt_of_le_of_lt (hk F G hg) (lt_add_of_pos_right _ hε)))).mono
        fun _ hn => le_of_lt hn
  intro hc F G hg
  exact le_of_forall_pos_le_add fun ε hε => le_of_tendsto
    (walk_limit E t (payoff (prescribed μ t) F G)) (hc F G hg ε hε)

/-- Only finite iterates of the uniform signed jump average appear
inside the limiting test. The mesh filter is the one used to construct
the original weak solution. -/
def WindowTests (d : ℕ) [NeZero d] : Prop :=
  ∀ μ : Measure (Space d), Standard μ → FewAtoms μ →
    ∀ t, Window μ t → WalkBound μ t ((d:ℝ)+1)

theorem window_tests_iff {d : ℕ} (hd : 2 ≤ d) :
    letI : NeZero d := ⟨by omega⟩
    Twin.bestConstant d = (d:ℝ)+1 ↔ WindowTests d := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨E,_,_,_⟩ := universal_realization hd
  change Twin.bestConstant d = (d:ℝ)+1 ↔ WindowTests d
  rw [atomic_window_iff E hd]
  constructor
  · exact fun h ρ hs ha τ hw => (walk_iff E hd hs hw.1.1.1 _).mp (h ρ hs ha τ hw)
  exact fun h ρ hs ha τ hw => (walk_iff E hd hs hw.1.1.1 _).mpr (h ρ hs ha τ hw)

#print axioms walk_iff
#print axioms window_tests_iff

end
end Landau.Sharp
