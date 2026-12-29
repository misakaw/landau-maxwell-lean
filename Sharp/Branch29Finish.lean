module
public import Sharp.Branch29Collect
public import Sharp.Branch29Scheme
public import Sharp.March29Delivers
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

namespace Mesh

variable (m : Mesh d T) (k : Fin d) (x : Space d)

def finalNode (w : m.Words) := m.path k x w m.grid.size

def packet := collect (m.finalNode k x)

theorem endpoint_positive (hd : 2 ≤ d) (ht : 0 < T) (hr : Limits k x r) (hs : m.Suitable r M)
    (w : m.Words) : (m.finalNode k x w).1.Q.PosDef := by
  have hn : m.grid.size ≠ 0 := by
    intro he
    have h := m.grid.last
    rw [he,m.grid.first] at h
    exact ht.ne h
  unfold finalNode
  generalize he : m.grid.size = n
  cases n with
  | zero => exact False.elim (hn he)
  | succ i => exact m.positive k x hd hr hs w (by omega)

theorem proper (hd : 2 ≤ d) (ht : 0 < T) (hr : Limits k x r) (hs : m.Suitable r M) :
    Sway.Proper (m.packet k x).w (m.packet k x).Q := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  exact collect_proper _ (m.endpoint_positive k x hd ht hr hs)

theorem packet_moments (hd : 2 ≤ d) :
    (∑ i, (m.packet k x).w i * ((m.packet k x).H i)^2) =
      2*T*Hot.transverse k x ∧
    (∑ i, (m.packet k x).w i * ((m.packet k x).H i)^4) ≤
      3*(2*T*Hot.transverse k x)^2 := by
  rw [packet,collect_moment,collect_moment]
  have h := m.variance k x hd (i:=m.grid.size) le_rfl
  have h' := m.moment₄ k x hd (i:=m.grid.size) le_rfl
  rw [m.grid.last] at h h'
  exact ⟨h,h'⟩

theorem terminal (hd : 2 ≤ d) (ht : 0 < T) (hr : Limits k x r) (hs : m.Suitable r M)
    (hf : Poly n f) :
    (m.U k x m.grid.size).eval f = (∫ z, f z ∂(m.packet k x).prob) ∧
    (m.V k x m.grid.size).eval f = (m.packet k x).signed f := by
  let _ : Nonempty (Fin d) := ⟨k⟩
  exact collect_read _ (m.endpoint_positive k x hd ht hr hs) hf

end Mesh

variable (m : ℕ → Mesh d T) (k : Fin d) (x : Space d)

theorem delivers (hd : 2 ≤ d) (ht : 0 < T) (hr : Limits k x r)
    (hs : ∀ᶠ j in atTop, (m j).Suitable r M) (hmesh : March.Fine (fun j => (m j).grid))
    (hc : 0 ≤ c) (hinv : ∀ᶠ j in atTop, ∀ i b, (((m j).packet k x).Q i)⁻¹ b b ≤ c) :
    March.Delivers (fun j => (m j).packet k x)
      (Measure.dirac x) M k (Hot.arm k x) T := by
  constructor
  · refine ⟨c,|2*T*Hot.transverse k x|,hc,abs_nonneg _,?_⟩
    filter_upwards [hs,hinv] with j hj hj'
    exact ⟨(m j).proper k x hd ht hr hj,hj',
      ((m j).packet_moments k x hd).1.trans_le (le_abs_self _)⟩
  refine ⟨fun j => (m j).grid,fun j => (m j).U k x,fun j => (m j).V k x,hmesh,
    start m k x,scheme m k x hd hr hs hmesh,?_⟩
  filter_upwards [hs] with j hj
  intro n f hf
  exact (m j).terminal k x hd ht hr hj hf

#print axioms Mesh.packet_moments
#print axioms Mesh.terminal
#print axioms delivers

end Branch
end
end Landau.Sharp
