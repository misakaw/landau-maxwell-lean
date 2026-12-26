module
public import Sharp.AxialRows
public import Sharp.PositiveInformation
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Axial

/-- The score and residual identities needed at the terminal time. -/
structure ScoreData (q : ℕ) (R T x P Q J : ℝ) (Ω : Type*) [MeasurableSpace Ω] where
  μ : Measure Ω
  p₀ : Ω → ℝ
  z : Ω → ℝ
  h : Ω → ℝ
  pᵢ : Fin q → Ω → ℝ
  y : Fin q → Ω → ℝ
  j : Fin q → Ω → ℝ
  hp₀ : MemLp p₀ 2 μ
  hz : MemLp z 2 μ
  hh : MemLp h 2 μ
  hpᵢ : ∀ i, MemLp (pᵢ i) 2 μ
  hy : ∀ i, MemLp (y i) 2 μ
  hj : ∀ i, MemLp (j i) 2 μ
  hp₀sq : (∫ ω, p₀ ω ^ 2 ∂μ) ≤
    (high q R x - drift q R x + moment q R T)/(low q R x * high q R x)
  hpᵢsq : ∀ i, (∫ ω, pᵢ i ω ^ 2 ∂μ) ≤
    (low q R x + (drift q R x - moment q R T)/q)/(low q R x * high q R x)
  hzsq : (∫ ω, z ω ^ 2 ∂μ) = cap q R x
  hysq : ∀ i, (∫ ω, y i ω ^ 2 ∂μ) = 1-R
  hp₀z : (∫ ω, p₀ ω * z ω ∂μ) = -1
  hpᵢy : ∀ i, (∫ ω, pᵢ i ω * y i ω ∂μ) = -1
  hhz : (∫ ω, h ω * z ω ∂μ) = 0
  hjy : ∀ i, (∫ ω, j i ω * y i ω ∂μ) = 0
  hhsq : (∫ ω, h ω ^ 2 ∂μ) ≤ P
  hjsq : ∀ i, (∫ ω, j i ω ^ 2 ∂μ) ≤ Q
  hbalance : x*J = -((∫ ω, p₀ ω * (h ω + A q R x*z ω) ∂μ) +
      ∑ i : Fin q, ∫ ω, pᵢ i ω * (j i ω + D q R x*y i ω) ∂μ)

theorem score_estimate {q : ℕ} {R T x p g P Q PB QB α J : ℝ}
    {Ω : Type*} [MeasurableSpace Ω]
    (hq : 0 < q) (hx : 0 < x) (hx1 : x < 1) (hC : 0 < cap q R x) (hE : 0 < 1-R)
    (hs : 0 < s x) (hα : 0 < α) (hα' : α < 1)
    (hr : Row q R T x PB QB p g α)
    (hP : P ≤ PB) (hQ : Q ≤ QB)
    (h : ScoreData q R T x P Q J Ω) :
    s x / u x * J < (q:ℝ)+2 := by
  obtain ⟨hu,hv,hp,hq',he⟩ :=
    information_bound hq hC hE h.hp₀ h.hz h.hh h.hpᵢ h.hy h.hj
      h.hp₀sq h.hpᵢsq h.hzsq h.hysq h.hp₀z h.hpᵢy h.hhz h.hjy h.hhsq h.hjsq h.hbalance
  have hb := sqrt_weighted_bound (by exact_mod_cast hq : (0:ℝ) < q)
    hα hα' hu hv hp hq' (hp.trans hP) (hq'.trans hQ) hP hQ hr.margin hr.square
  unfold L at hb
  have hu' : 0 < u x := pow_pos (sub_pos.mpr hx1) _
  have hi : x*J < ((q:ℝ)+2)*x*u x/s x := by linarith only [hb,he]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hu']
  rw [lt_div_iff₀ hs] at hi
  exact lt_of_mul_lt_mul_left (by linarith only [hi]) hx.le

end Axial

end
end Landau.Sharp
