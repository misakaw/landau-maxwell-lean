module
public import Sharp.Branch29Moment
public import Sharp.Stage29Local
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Branch
variable {d : ℕ}

open scoped BigOperators
open Landau.Sharp.Dual Dual.SplitHeat Landau.Dynamics Landau.Velocity.Atom Landau.Angular
open March (Readout Grid)
open Stage Roll
variable {T r c h : ℝ} {x z : Space d} {k : Fin d} {i n : ℕ}
  {M : ℝ → Space d} {f : Space d → ℝ}

theorem abs_avg {α : Type*} [Fintype α] {F G : α → ℝ} (h : ∀ i, |F i| ≤ G i) :
    |𝔼 i, F i| ≤ 𝔼 i, G i :=
  (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect (fun i _ => h i))

theorem point {A B D E F G H a b : ℝ} (hu : |A-(B+h*D)| ≤ a)
    (hv : |E-h*F| ≤ b) (he : G=H*A+E) :
    |G-H*B-h*(H*D+F)| ≤ |H| * a+b := by
  rw [he,show H*A+E-H*B-h*(H*D+F) = H*(A-(B+h*D))+(E-h*F) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _)) hv

theorem budget (p : Node d) (hd : 2 ≤ d) (hr : Limits k x r) (hs : Supply z h r)
    (hh : h ≤ 1) {u : Space d} (hm : Near z u (radius r h) (r+1))
    (hf : Seed.Control f (r+1) c) (hp : p.1.Fits r) :
    |(𝔼 w, (advance k x h z w p).2*(advance k x h z w p).1.out.eval f) -
      p.2*p.1.out.eval f - h*(p.2*p.1.out.eval (Velocity.backward u f) +
        4/order d*p.1.out.eval (Hot.twist k (Hot.arm k x) f))| ≤
      |p.2| * (11*c*radius r h^3) + 4*c*radius r h^3 := by
  apply point (hp.ordinary hd hr hs hh hm hf) (hp.signed hd hr hs hh hf)
  simp only [advance,add_mul,Finset.expect_add_distrib,← Finset.mul_expect]

namespace Mesh
variable (m : Mesh d T) (k : Fin d) (x : Space d)

theorem ordinary_error (hd : 2 ≤ d) (hr : Limits k x r) (hs : m.Suitable r M)
    (hi : i < m.grid.size) (hh : m.grid.dt i ≤ 1) (hf : Seed.Control f (r+1) c) :
    |(m.U k x (i+1)).eval f - (m.U k x i).eval f -
      m.grid.dt i * (m.U k x i).eval (Velocity.backward (M (m.grid.time i)) f)| ≤
        11*c*radius r (m.grid.dt i)^3 := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  simp only [U]
  rw [m.avg_next k x hi,sub_sub]
  unfold avg
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  exact average_error _ _ fun w => (m.fits k x hd hr hs w hi.le).ordinary
    hd hr (hs.supply _ hi) hh (hs.near _ hi) hf

theorem signed_error (hd : 2 ≤ d) (hr : Limits k x r) (hs : m.Suitable r M)
    (hi : i < m.grid.size) (hh : m.grid.dt i ≤ 1) (hf : Seed.Control f (r+1) c) :
    |(m.V k x (i+1)).eval f - (m.V k x i).eval f -
      m.grid.dt i * ((m.V k x i).eval (Velocity.backward (M (m.grid.time i)) f) +
        4/order d*(m.U k x i).eval (Hot.twist k (Hot.arm k x) f))| ≤
      (11*momentCap T k x+4)*c*radius r (m.grid.dt i)^3 := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  let u := radius r (m.grid.dt i)
  have ht : 0 ≤ u := (m.grid.nonneg hi).trans (hr.short ⟨m.grid.nonneg hi,hh⟩)
  have hc := hf.nn
  have hb := abs_avg (fun w => budget (m.path k x w i) hd hr (hs.supply i hi)
    hh (hs.near _ hi) hf (m.fits k x hd hr hs w hi.le))
  simp only [Finset.expect_sub_distrib,Finset.expect_add_distrib,← Finset.mul_expect,
    ← Finset.expect_mul,Fintype.expect_const] at hb
  simp only [V,U]
  rw [m.avg_next k x hi]
  refine hb.trans ?_
  have he := mul_le_mul_of_nonneg_right (m.mean_absolute k x hd hi.le)
    (show 0 ≤ 11*c*u^3 by positivity)
  unfold avg at he
  unfold u at he
  linarith only [he]

end Mesh

#print axioms Mesh.ordinary_error
#print axioms Mesh.signed_error

end Branch
end
end Landau.Sharp
