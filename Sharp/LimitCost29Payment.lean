module
public import Sharp.LimitCost29Uniform
public import Sharp.Rim29Reduction
public import Sharp.Arch29Limits
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace LimitCost
variable {d : ℕ}

open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open Landau.Velocity.Walk
open Flex (Mat)
open Arch (units time amount)
open Keel (low high)
open Hinge (precision adjusted corrected split)
open scoped Matrix BigOperators
variable {T ξ δ a b v : ℝ} {k i j : Fin d} {x : Space d}
open Moment (Series Read Test Computes combine)
open Recursion (Index State mean velocity cov rate)

open March (Grid)
open Branch (Word)
open Roll (Pair Sign)
variable {G : ℕ → Grid T} {C : ∀ n, Word (G n).size (Pair d)}
    {u : ℕ → ℝ} {D : Space d} {g : Grid T}
open Vista (Strip)
open Landau.Paper Landau.Paper.TwoBeamAudit
open BeamModel (beta)
open Vista (price mass bill travelTime)
variable {ι : Type*} [Fintype ι] {J : Cloud ι d} {M : Space d}
  {I s η ε : ℝ}
open Arch (signal signal_eq bounded_path signal_end)

def priceAt (d : ℕ) (δ T v I η : ℝ) :=
  price d δ T * scale T * Real.sqrt ((I+η)*(2*1*mass (beta d) (travelTime T) v)) +
    (bill d T v + η)

theorem pay_grid (hs : Standard J.start) (hu : Strip d T (diffusivity J.start k) v)
    (hg : Flux.increasing g) (ht : s ∈ Ioc 0 (scale T)) (hm : 0 ≤ M k)
    (he : 0 ≤ η) (ha : signal J k g s ≤ bill d T v + η)
    (hr : ∀ ξ ∈ Icc s (scale T), Arch.rate J k g M ξ ≤ I+η) :
    Rim.middle J k g ≤ priceAt d (diffusivity J.start k) T v I η := by
  have hd : 2 ≤ d := by have := hu.dim; omega
  have hf := hu.fpos
  have hb : 0 ≤ bill d T v := mul_nonneg (Real.sqrt_nonneg _) hu.pos.le
  rw [signal_eq J k g M, mul_comm,← le_div_iff₀ hf] at ha
  have hl := Sway.integrate (fun i => (J.positive i).le)
    (fun i => Rim.amplitude_nn hd hu.time.le k (J.z i)) zero_lt_one ht.2 hm
    (div_nonneg (add_nonneg hb he) hf.le) ha (fun _ hx => bounded_path hu hg ht.1 hx M)
    hr (Rim.amplitude_sum hs hu).le
  have hh := mul_le_mul_of_nonneg_left hl hf.le
  rw [mul_add,mul_div_cancel₀ _ hf.ne',← signal_eq J k g M,signal_end hu] at hh
  unfold priceAt
  linarith only [hh,mul_nonneg (mul_nonneg hf.le (Real.sqrt_nonneg
    ((I+η)*(2*1*mass (beta d) (travelTime T) v)))) ht.1.le]

theorem payment [NeZero d] (hs : Standard J.start)
    (hu : Strip d T (diffusivity J.start k) v) (ha : 0 ≤ a)
    (hz : ∀ x, Beryl.Limit k x T (diffusivity J.start k))
    (h : Bounded k T (diffusivity J.start k) a b I) :
    Hot.payment J k T ≤ priceAt d (diffusivity J.start k) T v I 0 +
      Rim.penalty d (diffusivity J.start k) T v := by
  have hi := Beryl.combine hs hu fun x => (hz x).initial (Pearl.method_of_one_exp d) hu
  have hm : 0 ≤ split k a b k := by simpa [split] using ha
  let C := priceAt d (diffusivity J.start k) T v I
  have hc : Continuous C := by unfold C priceAt; fun_prop
  rw [Flux.bound_iff (by have := hu.dim; omega) hs hu.time]
  intro ε he
  have hv : ∀ᶠ r in 𝓝[>] (0:ℝ), C r < C 0 + ε :=
    hc.continuousWithinAt.eventually (Iio_mem_nhds (lt_add_of_pos_right _ he))
  have hx : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ C r < C 0 + ε := by
    filter_upwards [self_mem_nhdsWithin,hv] with r hr hl
    exact ⟨hr,hl⟩
  obtain ⟨η,hp,ht⟩ := hx.exists
  obtain ⟨s,h₀,hw⟩ := hi.initial hu.time η hp
  obtain ⟨r,hr,hb⟩ := uniform hs hu h h₀ hp
  obtain ⟨g,hg,hl⟩ := hw _ (lt_min he hr)
  have hh : Flux.Tiny ε g := fun i hx => ⟨(hg i hx).1,(lt_min_iff.mp (hg i hx).2).1⟩
  have hh' : Flux.Tiny r g := fun i hx => ⟨(hg i hx).1,(lt_min_iff.mp (hg i hx).2).2⟩
  have hy := pay_grid hs hu hh.increasing h₀ hm hp.le hl (hb g hh')
  refine ⟨g,hh,?_⟩
  unfold C at ht
  linarith only [Rim.difference hs hu hh.increasing,hy,ht]

#print axioms pay_grid
#print axioms payment

end LimitCost
end
end Landau.Sharp
