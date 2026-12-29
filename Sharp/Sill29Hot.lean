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
variable [NeZero q] (h : Ties d f) (x : State q)
include h

theorem drift_hh (w : Coefs) :
    (q:ℝ)⁻¹*f.B*f.B*tr (f.base 1 x)+w .hotHeat =
      f.top 0 (wind d x)+f.raise (q:ℝ)⁻¹ w x := by
  simp only [Frame.top,wind,tr_unit,Frame.trC,Frame.raise,Frame.dm,Frame.dB]
  linear_combination f.B^2*f.b*inv_dim q - f.B*h.gap₀ x

theorem deriv_hh (v : Coefs) :
    (q:ℝ)⁻¹*f.u*f.B*tr (f.base 1 x)+(q:ℝ)⁻¹*f.B*f.B*tr (f.base₁ 1 x)+
      (q:ℝ)⁻¹*f.B*f.u*tr (f.base 1 x)+v .hotHeat =
        f.top₁ 0 (wind d x)+f.raise₁ (q:ℝ)⁻¹ v x := by
  simp only [Frame.top₁,wind,tr_unit,Frame.trC,Frame.trD,Frame.raise₁,
    Frame.dh,Frame.dB,Frame.du]
  linear_combination (2*f.u*f.B*f.b+f.B^2*f.l)*inv_dim q -
    f.u*h.gap₀ x - f.B*h.variation₀ x

#print axioms deriv_hh
end Ties

end Sill
end
end Landau.Sharp
