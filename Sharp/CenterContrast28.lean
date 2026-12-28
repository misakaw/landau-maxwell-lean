module
public import Sharp.CenterPoint28
public import Sharp.MovingIncrement28
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable {d : ℕ} {ν : Curve d} {μ : Measure (Space d)} {s t a b r h : ℝ}

namespace Center

open Landau.Dynamics Landau.Velocity.Atom


variable [NeZero d] {θ c : ℝ} {β τ : ℕ → ℝ}

/-- The same auxiliary cloud supplies the central branch at both times. -/
theorem realize (hd : 2 ≤ d) (hb : b ∈ Icc (0:ℝ) 1) :
    ∃ (s : Finset (Space d)) (C : Cloud (↥s) d) (i : ↥s),
      Standard C.start ∧ C.z i = 0 ∧
      MinDiffusion C.start (diffusivity C.start 0) ∧ diffusivity C.start 0 = b ∧
      ∀ t, 0 < t → Peak.lawAt (point d b) t = tagFlow C i t := by
  obtain ⟨s,C,hC,hdg,hc⟩ := Peak.envelope (valid (d := d) hb)
  obtain ⟨i,hi⟩ := hc 0
  have he (j : Fin d) : diffusivity C.start j = Thin.delta (point d b) j := by
    rw [diffusivity,Thin.delta,hdg]
  have hh := (he 0).trans (hot hd hb)
  refine ⟨s,C,i,hC,hi.trans (zero d b),?_,hh,?_⟩
  · rw [hh]
    exact ⟨hb.1,hb.2,fun j => (lower hd hb j).trans_eq (he j).symm⟩
  intro t ht
  have hw : Peak.data (point d b) t = Moving.data 0 t C.start := by
    ext j
    simp only [Peak.data,Moving.data,diffusivity,hdg]
  rw [central,Peak.branch,Peak.source,hw,← hi,Moving.tag_eq hd hC 0 ht]

def H (d : ℕ) [NeZero d] (b t : ℝ) := entropyAt (Peak.lawAt (point d b)) t

theorem increment (hd : 2 ≤ d) (hb : ∀ n, β n ∈ Icc (0:ℝ) 1)
    (ht : Tendsto τ atTop (𝓝[>] 0))
    (hc : Tendsto (fun n => β n/τ n) atTop (𝓝 c)) (hθ : 0 < θ) :
    Tendsto (fun n => H d (β n) (θ*τ n) - H d (β n) (τ n) - Moving.price d θ)
      atTop (𝓝 (Moving.increment (0 : Fin d) c θ 0)) := by
  choose s C i hs hz hm he h using fun n => realize hd (hb n)
  have hrat : Tendsto (fun n => diffusivity (C n).start 0 / τ n) atTop (𝓝 c) := by
    simpa only [he] using hc
  have hv : Tendsto (fun n => Moving.label 0 (τ n) ((C n).z (i n))) atTop
      (𝓝 (0 : Space d)) := by
    apply tendsto_const_nhds.congr
    intro n
    ext j
    simp [Moving.label,hz]
  apply (Moving.increment_limit (B := C) (k := i) hd hs hm ht hrat hv hθ).congr'
  filter_upwards [ht.eventually self_mem_nhdsWithin] with n hn
  have hp : 0 < τ n := hn
  simp only [Moving.excess,H,entropyAt,h n _ hp,h n _ (mul_pos hθ hp)]

theorem zero_increment (d : ℕ) [NeZero d] (θ : ℝ) :
    Moving.increment (0 : Fin d) 0 θ 0 = 0 := by
  have he : Moving.zoom (0 : Fin d) θ 0 = 0 := by ext i; simp [Moving.zoom]
  rw [Moving.increment,he,zero_div,sub_self]

#print axioms realize
#print axioms increment

end Center

end
end Landau.Sharp
