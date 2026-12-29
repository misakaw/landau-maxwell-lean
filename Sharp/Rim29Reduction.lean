module
public import Sharp.Rim29Rate
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Rim
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open March (Grid)
open Branch Stage Roll
open Flex (Mat)
open Trace29 (rotatedDiag rotatedFamily)
open scoped Matrix BigOperators
variable {μ : Measure (Space d)} {T r t h s : ℝ}
  {x z : Space d} {k : Fin d} {i n : ℕ} {A B : Mat d} {g : Grid T}
open Trace29 (pathHeatStep pathDriftStep physicalStepVariance rotatedPerturbation)
open BeamModel (beta)
variable {δ θ : ℝ} {a : Space d}
open Sway (Track)
open scoped MatrixOrder
variable {O : Fin g.size → Mat d}
open Vista (Strip travelTime loadAt mass rateCap spent price bill)
variable {m : Mesh d T} {v : ℝ} {ι : Type*} [Fintype ι] {J : Cloud ι d}
open Landau.Paper Landau.Paper.TwoBeamAudit
variable [NeZero d]

theorem difference (hs : Standard J.start)
    (hu : Strip d T (diffusivity J.start k) v) (hg : Flux.increasing g) :
    Flux.cost J k g ≤ middle J k g + penalty d (diffusivity J.start k) T v := by
  have hc := (actual_constraints hs hu.dim hu.range.1.le).1
  exact hc.difference hs hu hg fun _ hθ i => rate hs hu _ (J.z i) hθ

def Centered (J : Cloud ι d) (k : Fin d) (T v : ℝ) : Prop :=
  ∀ ε, 0 < ε → ∃ g : Grid T, Flux.Tiny ε g ∧
    middle J k g ≤ allowance d (diffusivity J.start k) T v + ε

theorem payment (hs : Standard J.start)
    (hu : Strip d T (diffusivity J.start k) v) (h : Centered J k T v) :
    Hot.payment J k T ≤ Flame.envelope (scale T) v := by
  have hc := (actual_constraints hs hu.dim hu.range.1.le).1
  exact hc.transfer hs hu (fun _ _ _ hθ i => rate hs hu _ (J.z i) hθ) h

/-- Equalizing the cold prescription is legitimate at the displayed
cost, with no extra restrictions on the individual cold moments. -/
theorem of_centered (hd : 4 ≤ d)
    (h : ∀ m : ℕ, m ≤ d+d*(d+1)/2+1 → ∀ J : Cloud (Fin m) d, Standard J.start →
      ∀ k : Fin d, MinDiffusion J.start (diffusivity J.start k) →
        ∀ t w, Strip d t (diffusivity J.start k) w → Centered J k t w) :
    allTimes d = (d:ℝ≥0∞)+1 :=
  Vista.suffices_on_strip hd fun m hm J hs k hk t w hu =>
    payment hs hu (h m hm J hs k hk t w hu)

#print axioms difference
#print axioms payment
#print axioms of_centered

end Rim
end
end Landau.Sharp
