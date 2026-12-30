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

theorem row_hot_19 : inspect false 19 = true := by decide +kernel

theorem row_hot_20 : inspect false 20 = true := by decide +kernel

theorem row_hot_21 : inspect false 21 = true := by decide +kernel

theorem row_hot_22 : inspect false 22 = true := by decide +kernel

theorem row_hot_23 : inspect false 23 = true := by decide +kernel

theorem row_hot_25 : inspect false 25 = true := by decide +kernel

theorem row_hot_26 : inspect false 26 = true := by decide +kernel

theorem row_hot_27 : inspect false 27 = true := by decide +kernel

theorem row_hot_28 : inspect false 28 = true := by decide +kernel

theorem row_hot_29 : inspect false 29 = true := by decide +kernel

end Crate
end
end Landau.Sharp
