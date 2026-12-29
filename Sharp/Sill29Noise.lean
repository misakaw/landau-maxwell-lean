module
public import Sharp.Sill29Means
public import Sharp.Sill29Pair
public import Sharp.SingleAxis29Noise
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

open SingleAxis (Clean axis hot_vec cold_vec hot_right hot_left cold_left cold_right
  at_hot at_cold)
open Recursion (swing mean velocity cov)
open scoped Matrix
variable (k : Fin (q+1)) (x : State q) (u : Fin q) (c a : ℝ)

theorem Ties.noise (h : Ties d f) (hw : Clean q w v) (ha : Aligned w v f) :
    SingleAxis.noise k (c*a) w v (f.piece k c 1 x) u =
      f.piece k c 0 (gust d a x u) := by
  rw [hw.noise]
  have he : f.piece k c 1 x .one = 1 := rfl
  have hc : Recursion.cov (f.piece k c 1 x) = f.main k 1 x := rfl
  have hr : Recursion.rate (f.piece k c 1 x) = f.tangent k 1 x := rfl
  simp only [he,one_smul,ha.B,ha.S,ha.u,ha.s,hc,hr]
  rw [h.position k x u c a,h.speed k x u c a,h.rate k x u a,h.cov k x u a]
  rfl

#print axioms Ties.noise

end Sill
end
end Landau.Sharp
