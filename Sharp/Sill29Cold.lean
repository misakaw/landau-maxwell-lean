module
public import Sharp.Sill29Rates
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Sill
variable {d : ℕ}

open LatticeFlow (Bounded Coeff Motion Expansion Regular poly)
variable {q : ℕ} {i j u : Fin q} {a b c t : ℝ}
open SingleAxis (join join_hot join_cold block block_hh block_hc block_ch block_cc)
open Recursion (Index pack)
open Flex (Mat)
variable {k : Fin (q+1)} {x : State q}
open Hinge (Coefs)
variable {d : Data} {f : Frame} {w v : Coefs}

namespace Ties
variable (h : Ties d f) (x : State q)
include h

theorem drift_cc (w : Coefs) (i j : Fin q) :
    (q:ℝ)⁻¹*f.S*f.S*f.top 1 x*diag i j+w .coldHeat*diag i j =
      f.base 0 (wind d x) i j+f.db (q:ℝ)⁻¹ w*diag i j := by
  simp only [Frame.base,wind,Frame.top,Frame.db]
  linear_combination (q:ℝ)⁻¹*f.S*diag i j*h.gap₀ x

theorem deriv_cc (v : Coefs) (i j : Fin q) :
    (q:ℝ)⁻¹*f.s*f.S*f.top 1 x*diag i j+(q:ℝ)⁻¹*f.S*f.S*f.top₁ 1 x*diag i j+
      (q:ℝ)⁻¹*f.S*f.s*f.top 1 x*diag i j+v .coldHeat*diag i j =
        f.base₁ 0 (wind d x) i j+f.dl (q:ℝ)⁻¹ v*diag i j := by
  simp only [Frame.base₁,wind,Frame.top,Frame.top₁,Frame.dl]
  linear_combination (q:ℝ)⁻¹*diag i j*(f.s*h.gap₀ x+f.S*h.variation₀ x)

theorem drift_hc (i : Fin q) :
    -(q:ℝ)⁻¹*f.B*f.S*f.side x i = f.side (wind d x) i := by
  simp only [Frame.side,wind,h.L]
  ring

theorem deriv_hc (i : Fin q) :
    -(q:ℝ)⁻¹*f.u*f.S*f.side x i + -(q:ℝ)⁻¹*f.B*f.S*f.side₁ x i +
      -(q:ℝ)⁻¹*f.B*f.s*f.side x i = f.side₁ (wind d x) i := by
  simp only [Frame.side,Frame.side₁,wind,h.L]
  linear_combination (q:ℝ)⁻¹*f.N*x.R i*h.L₁

#print axioms deriv_cc
#print axioms deriv_hc
end Ties

end Sill
end
end Landau.Sharp
