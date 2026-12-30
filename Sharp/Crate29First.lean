module
public import Sharp.Crate29Inspect
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crate

set_option maxHeartbeats 90000000 in
theorem first : inspect false 24 = true := by decide +kernel

#print axioms first

end Crate
end
end Landau.Sharp
