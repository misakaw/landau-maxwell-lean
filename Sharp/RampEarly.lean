module
public import Sharp.HighLoad
public import Sharp.SmallLoad
public import Sharp.Frontier
public import Sharp.RampPass
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity Landau.Velocity.Walk MeasureTheory Set Filter Topology
open scoped ENNReal Interval
open Landau.Dynamics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000


variable {d : ℕ} {ν : Curve d} {t a b : ℝ}

variable {δ A B : ℝ}


theorem ramp_load (hv : MomentFlow ν) (ht : 0<t) (n : ℕ)
    (hr : Regular (flowLog ν (regR n) (regS n) t))
    (hm : MinDiffusion (ν 0) δ) (hp : 0<δ) (hz : δ ≤ width d)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (he : scale t = δ*x/(1+1/order d)) :
    sliceCost ν n t ≤ x*rampSource (1/order d) x/(1+1/order d) := by
  have hd := hv.dim
  by_cases h₂ : d=2
  · subst d
    rw [show 1/order 2 = 1 by norm_num [order] ] at he ⊢
    rw [show width 2 = 31/100 by norm_num [width] ] at hz
    rw [show (1:ℝ)+1=2 by norm_num] at he
    exact (load_two hv ht n hr hm hp hz hx he).trans (ramp_plane hx)
  by_cases h₃ : d=3
  · subst d
    rw [show 1/order 3 = 1/2 by norm_num [order] ] at he ⊢
    rw [show width 3 = 2/5 by norm_num [width] ] at hz
    rw [show (1:ℝ)+1/2=3/2 by norm_num] at he
    exact (load_three hv ht n hr hm hp hz hx he).trans (ramp_space hx)
  simp only [width,ite_eq_right h₂,ite_eq_right h₃] at hz
  exact high_load (by omega) hv ht n hr hm hp hz hx he

def rampWidth (d : ℕ) (t : ℝ) := ((d:ℝ)/order d)*scale t

theorem ramp_early (hv : MomentFlow ν) (ht : 0<t)
    (h : ∀i, rampWidth d t ≤ diffusivity (ν 0) i) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  let δ := rampWidth d t
  have hd := hv.dim
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) < d := by linarith
  have hq := order_pos hd
  have hs := (scale_range ht).1
  have hδ : 0<δ := by unfold δ rampWidth; positivity
  by_cases hz : width d ≤ δ
  · exact wide_cap hv ht (fun i => hz.trans (h i))
  have hm := min_of_lower hv hδ.le h
  let m := 1/order d
  let k := (1+m)/δ
  have hm₀ : 0 ≤ m := by unfold m; positivity
  have hm₁ : m≤1 := by unfold m; field_simp; unfold order; linarith
  have hn : (d:ℝ)/order d=1+m := by unfold m; field_simp; unfold order; ring
  have hq' : m/(1+m)=1/(d:ℝ) := by rw [← hn]; unfold m; field_simp
  have hk : 0 < k := by unfold k; positivity
  have he (r : ℝ) : scale r = δ*(k*scale r)/(1+m) := by unfold k; field_simp
  have hk' : k*scale t ≤1 := by
    unfold k
    rw [div_mul_eq_mul_div,div_le_iff₀ hδ,one_mul,← hn]
    exact le_rfl
  exact ramp_cap hv ht ⟨hm₀,hm₁⟩ hq' hk hk' (fun r hr hx n hreg =>
    ramp_load hv hr n hreg hm hδ (lt_of_not_ge hz).le hx (he r))

theorem ramp_temperature (hv : MomentFlow ν) (ht : 0<t)
    (h : ∀i, diagonal (ν 0) i ≤ (d:ℝ)*Real.exp (-2*t)) :
    ScaledD ν t ≤ (d:ℝ)+1 := by
  apply ramp_early hv ht
  intro i
  have hq := order_pos hv.dim
  rw [diffusivity,le_div_iff₀ hq,rampWidth,mul_right_comm, div_mul_cancel₀ _ hq.ne',scale]
  linarith only [h i]

#print axioms ramp_temperature

end
end Landau.Sharp
