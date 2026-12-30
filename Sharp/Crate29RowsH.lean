module
public import Sharp.Crate29Inspect
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

/- Closed arithmetic checks for the hot system. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 9000

theorem row_hot_104 : inspect false 104 = true := by decide +kernel

theorem row_hot_105 : inspect false 105 = true := by decide +kernel

theorem row_hot_106 : inspect false 106 = true := by decide +kernel

theorem row_hot_107 : inspect false 107 = true := by decide +kernel

theorem row_hot_108 : inspect false 108 = true := by decide +kernel

theorem row_hot_109 : inspect false 109 = true := by decide +kernel

theorem row_hot_110 : inspect false 110 = true := by decide +kernel

theorem row_hot_111 : inspect false 111 = true := by decide +kernel

theorem row_hot_112 : inspect false 112 = true := by decide +kernel

end Crate
end
end Landau.Sharp
