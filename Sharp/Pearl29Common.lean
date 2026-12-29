module
public import Sharp.Pearl29Transfer
public import Sharp.Pearl29Square
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Pearl
variable {d : ℕ}

open Landau.Velocity.LocalLimit Landau.Velocity.Atom Landau.Angular Landau.Sharp.Dual
open Glide
variable {k : Fin d} {n : ℕ} {g f z p q w : Space d → ℝ}
  {F P : ℕ → Space d → ℝ} {R : ℕ → Packet d} {μ : Measure (Space d)}
  {a b t u c r s L M K B : ℝ}

theorem regular (h : Vane.Caps R k 1 L) :
    ∀ᶠ i in atTop, Regular k (R i).density ((R i).score k) 1 3 ∧
      Continuous ((R i).score k) := by
  obtain ⟨B,hb⟩ := h
  filter_upwards [hb] with i hi
  exact ⟨by simpa only [one_pow,mul_one] using hi.regular,
    (hi.proper.score_smooth (R i).Y k).continuous⟩

theorem four (h : Vane.Caps R k 1 L) (ho : Chime.Converges (fun i => (R i).prob) μ)
    (hz : Poly n z) :
    ∃ M, ∀ᶠ i in atTop, Bound (Glide.quad (R i).density z) M := by
  obtain ⟨M,hm⟩ := h.fourth ho hz
  obtain ⟨B,hb⟩ := h
  refine ⟨M,?_⟩
  filter_upwards [hb,hm] with i hi he
  obtain ⟨u,hu⟩ := hi.some_bound
  exact hu.fourth he.1 he.2

/-- A single polynomial approximates the score of every sufficiently
late observation. No smoothness assumption on the limiting law enters. -/
theorem common [IsProbabilityMeasure μ] (hd : 2 ≤ d)
    (hc : Lyre.Determinate d) (hm : Chime.Moments μ) (ht : Lyre.Light μ)
    (h : Vane.Caps R k 1 L) (ho : Chime.Converges (fun i => (R i).prob) μ)
    (hw : Weak R μ) (ha : 0 < a) :
    ∃ n z, Poly n z ∧ ∀ᶠ i in atTop, Bound (loss (R i).density ((R i).score k) z) a := by
  obtain ⟨g,hg,he,hl⟩ := limit_exists h hd ho hw
  subst μ
  have ha' : 0 < a/4 := by positivity
  have hr := regular h
  obtain ⟨w,hw',⟨B,_,hb⟩,hl'⟩ := uniform hg hl hr ha'
  obtain ⟨n,z,hz,hh⟩ := approx hc hm ht hg hw' hb (show 0 < a/4/3 by positivity)
  obtain ⟨M,hM⟩ := four h ho hz
  have he' := transfer hg hl (hr.mono fun _ h => h.1) hz.smooth.continuous hM hw' hb ha' hh
  refine ⟨n,z,hz,?_⟩
  filter_upwards [hr,hl',he'] with i hi hu hv
  exact (twice ⟨hi.1.int,hi.1.nonneg⟩ hi.2 hz.smooth.continuous hu hv).weaken (by linarith)

#print axioms common

end Pearl
end
end Landau.Sharp
