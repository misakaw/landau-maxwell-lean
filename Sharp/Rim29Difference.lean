module
public import Sharp.Rim29Cloud
public import Sharp.Flux29Uniform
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

structure Correction (μ : Measure (Space d)) (k : Fin d) (a : Space d) : Prop where
  match_at_one : Match μ k (diffusivity μ k) a
  bounded : ∀ b, |a b| ≤ diffusivity μ k
  lower : ∀ b, -(1-beta d)*diffusivity μ k ≤ a b
  axis : a k = 0

def penalty (d : ℕ) (δ T v : ℝ) :=
  Real.sqrt (spent δ*(2*rateCap (beta d)*mass (beta d) (travelTime T) v))

theorem Correction.cap (h : Correction J.start k a)
    (hu : Strip d T (diffusivity J.start k) v)
    (g : Grid T) (hθ : θ ∈ Icc (0:ℝ) 1) (i : ι) :
    (tracks J k a g i).BoundedAt k 0 (rateCap (beta d)) (amplitude T k (J.z i)) θ :=
  Rim.bounded hu.dim hu.time hu.short (Ioc_subset_Icc_self hu.range)
    h.bounded h.lower h.axis hθ _ _ _

theorem Correction.difference (h : Correction J.start k a) (hs : Standard J.start)
    (hu : Strip d T (diffusivity J.start k) v) (hg : Flux.increasing g)
    (hr : ∀ θ ∈ Icc (0:ℝ) 1, ∀ i, (tracks J k a g i).rate θ ≤ spent (diffusivity J.start k)) :
    Flux.cost J k g ≤ middle J k g + penalty d (diffusivity J.start k) T v := by
  have hd : 2 ≤ d := by have := hu.dim; omega
  have hp : 0 < rateCap (beta d) := by
    have hj := BeamModel.j_pos hd
    unfold Vista.rateCap
    positivity
  have hw := Sway.difference (fun i => (J.positive i).le)
    (fun i => amplitude_nn hd hu.time.le k (J.z i)) hp zero_le_one
    (show (0 : Space d) k = 0 from rfl) (fun _ hθ => h.cap hu g hθ)
    (fun θ hθ => charge_le J (hr θ hθ)) (amplitude_sum hs hu).le
  rw [sub_zero,mul_one,start_eq,end_eq hd hu.time hg h.match_at_one
    (fun i => (h.cap hu g (right_mem_Icc.mpr zero_le_one) i).smooth.self_of_nhds.proper)] at hw
  exact hw

def allowance (d : ℕ) (δ T v : ℝ) :=
  price d δ T*scale T*Real.sqrt (5/4*(2*1*mass (beta d) (travelTime T) v)) + bill d T v

theorem covered (hu : Strip d T δ v) :
    allowance d δ T v + penalty d δ T v ≤ Flame.envelope (scale T) v :=
  hu.conclusion (B:=bill d T v) le_rfl le_rfl

/-- If the averaged cold prescription satisfies its estimate on
arbitrarily fine finite grids, so does the signed observable after the
explicit cost of reintroducing anisotropy. -/
theorem Correction.transfer [NeZero d] (h : Correction J.start k a) (hs : Standard J.start)
    (hu : Strip d T (diffusivity J.start k) v)
    (hr : ∀ (g : Grid T), Flux.increasing g → ∀ θ ∈ Icc (0:ℝ) 1, ∀ i,
      (tracks J k a g i).rate θ ≤ spent (diffusivity J.start k))
    (hc : ∀ ε, 0 < ε → ∃ g : Grid T, Flux.Tiny ε g ∧
      middle J k g ≤ allowance d (diffusivity J.start k) T v + ε) :
    Hot.payment J k T ≤ Flame.envelope (scale T) v := by
  rw [Flux.bound_iff (by have := hu.dim; omega) hs hu.time]
  intro ε he
  obtain ⟨g,hg,hB⟩ := hc ε he
  refine ⟨g,hg,?_⟩
  have hl := h.difference hs hu hg.increasing (hr g hg.increasing)
  linarith only [hl,hB,covered hu]

#print axioms Correction.difference
#print axioms Correction.transfer

end Rim
end
end Landau.Sharp
