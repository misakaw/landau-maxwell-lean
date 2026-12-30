module
public import Sharp.Facet29Box
public import Sharp.Facet29Check0
public import Sharp.Facet29Check1
public import Sharp.Facet29Check2
public import Sharp.Facet29Check3
public import Sharp.Facet29Check4
public import Sharp.Facet29Check5
public import Sharp.Facet29Check6
public import Sharp.Facet29Check7
public import Sharp.Facet29Check8
public import Sharp.Facet29Check9
public import Sharp.Facet29Check10
public import Sharp.Facet29Check11
@[expose] public section
namespace Landau.Sharp
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Facet

theorem checked : Checked := by
  intro b i hi
  cases b <;> fin_cases i
  · exact ⟨_,below0⟩
  · exact ⟨_,below1⟩
  · exact ⟨_,below2⟩
  · exact ⟨_,below3⟩
  · exact ⟨_,below4⟩
  · exact ⟨_,below5⟩
  · exact ⟨_,below6⟩
  · exact ⟨_,below7⟩
  · exact ⟨_,below8⟩
  · exact ⟨_,below9⟩
  · exact ⟨_,below10⟩
  · exact ⟨_,below11⟩
  · exact False.elim ((by decide : ¬ (12:Quarry.Index).val < 12) hi)
  · exact ⟨_,above0⟩
  · exact ⟨_,above1⟩
  · exact ⟨_,above2⟩
  · exact ⟨_,above3⟩
  · exact ⟨_,above4⟩
  · exact ⟨_,above5⟩
  · exact ⟨_,above6⟩
  · exact ⟨_,above7⟩
  · exact ⟨_,above8⟩
  · exact ⟨_,above9⟩
  · exact ⟨_,above10⟩
  · exact ⟨_,above11⟩
  · exact False.elim ((by decide : ¬ (12:Quarry.Index).val < 12) hi)

#print axioms checked

end Facet
end
end Landau.Sharp
