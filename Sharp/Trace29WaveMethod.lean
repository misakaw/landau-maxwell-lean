module
public import Sharp.Pearl29Joint
public import Sharp.Trace29Wave
@[expose] public section
namespace Landau.Sharp
open Landau.Velocity MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal Interval
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Pearl

theorem method_of_one_exp (d : ℕ) : Method d := by
  constructor
  · intro μ ν hμ hν hmμ hmν htμ htν hmom
    exact Chime.moments_eq_of_one_exp hmμ hmν htν hmom
  · intro R μ hμ hm ht hconv htail φ hφ hc
    exact Chime.Converges.weak_one_exp hconv hm ht htail φ hφ hc

end Pearl
end
end Landau.Sharp
