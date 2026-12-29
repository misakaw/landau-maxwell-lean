module
public import Sharp.Glide29Loss
public import Sharp.Glide29Stable
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Glide
variable {d : ℕ}

open Landau.Velocity.LocalLimit
variable {f g b a p q : Space d → ℝ} {c h t K : ℝ} {k : Fin d}
variable {z : Space d → ℝ} {r s L M C A : ℝ}
variable {F P : ℕ → Space d → ℝ}

/-- Bounds imposed before taking limits. The approximation parameter
is the natural number n, and h is an arbitrary forward step. -/
structure Regular (k : Fin d) (f p : Space d → ℝ) (c L : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  int : Integrable f
  unit : (∫ x, f x) = 1
  deriv : Integrable (derivMass f p)
  center : (∫ x, derivMass f p x) = 0
  support : ∀ h : ℝ, 0 < h →
    ∀ x, f x+h*derivMass f p x-c*h^2/2*f x ≤ f (x+h • e k)
  moment : Bound (quad f p) L

structure Smooth (k : Fin d) (g q : Space d → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ g x
  int : Integrable g
  deriv : Integrable (derivMass g q)
  slope : ∀ x, HasDerivAt (fun s : ℝ => g (x+s • e k)) (derivMass g q x) 0

structure Strong (k : Fin d) (F P : ℕ → Space d → ℝ) (g q : Space d → ℝ)
    (c L : ℝ) : Prop where
  cap : 0 ≤ c
  out : Smooth k g q
  approx : ∀ᶠ n in atTop, Regular k (F n) (P n) c L
  limit : Tendsto (fun n => gap (F n) g) atTop (𝓝 0)

theorem Strong.gradient (h : Strong k F P g q c L) :
    Tendsto (fun n => gap (derivMass (F n) (P n)) (derivMass g q)) atTop (𝓝 0) := by
  apply strong_derivative (c:=c) h.out.int h.out.deriv h.out.slope _ h.limit
  filter_upwards [h.approx] with n hn
  exact ⟨hn.int,hn.deriv,fun _ ht =>
    remainder hn.int hn.deriv hn.nonneg h.cap hn.unit hn.center ht (hn.support _ ht)⟩

theorem Strong.upper (h : Strong k F P g q c L)
    (he : Bound (loss g q z) s) (hr : s < r)
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (loss (F n) (P n) z) ∧
      Bound (quad (F n) z) M) :
    ∀ᶠ n in atTop, Bound (loss (F n) (P n) z) r := by
  have h0 : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h₁ : Tendsto (fun x => s+4*x^2*(L+M)) (𝓝[>] (0:ℝ)) (𝓝 s) := by
    simpa using ((((h0.pow 2).const_mul 4).mul_const (L+M)).const_add s)
  obtain ⟨x,hx,hy⟩ := (eventually_mem_nhdsWithin.and (h₁.eventually (gt_mem_nhds hr))).exists
  have hx' : 0 < x := hx
  let K := x⁻¹
  have hk : 0 < K := inv_pos.mpr hx'
  have ht : Tendsto (fun n => s + 4*K*gap (derivMass (F n) (P n)) (derivMass g q) +
      2*K^2*gap (F n) g + 4/K^2*(L+M)) atTop (𝓝 (s+4*x^2*(L+M))) := by
    rw [show s+4*x^2*(L+M) = s+4/K^2*(L+M) by simp [K,div_eq_mul_inv] ]
    simpa only [mul_zero,add_zero] using
      (((h.gradient.const_mul (4*K)).const_add s).add
        (h.limit.const_mul (2*K^2))).add_const (4/K^2*(L+M))
  filter_upwards [h.approx,hm,ht.eventually (gt_mem_nhds hy)] with n hn hd ht'
  exact (loss_bound hk hn.int h.out.int hn.nonneg h.out.nonneg hn.deriv
    h.out.deriv hd.1 he hn.moment hd.2).weaken ht'.le

#print axioms Strong.gradient
#print axioms Strong.upper

end Glide
end
end Landau.Sharp
