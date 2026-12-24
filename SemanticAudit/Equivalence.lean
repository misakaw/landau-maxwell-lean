module

public import SemanticAudit.Multiplier
public import SemanticAudit.ValueSet
public import SemanticAudit.FiniteRough
public import SemanticAudit.SmoothReduction

@[expose] public section

/-! Logical comparisons. This file never invokes the proof of the main inequality. -/

namespace Article

/-- Each component has the same external question on the left.
All statements here are closed, with no hypotheses about the decay rate. -/
theorem exact_equivalence :
    (Question ↔ OriginalStatement) ∧
    (Question ↔ AllMasses) ∧
    (Question ↔ DirectPDEQuestion) ∧
    (Question ↔ TabaryMixed) ∧
    (Question ↔ MixedQuestion) ∧
    (Question ↔ TabaryQuestion) ∧
    (Question ↔ ClassicalQuestion) ∧
    (Question ↔ SmoothQuestion) ∧
    (Question ↔ SmoothPDEQuestion) :=
  ⟨question_iff_original, question_iff_all_masses, question_iff_pde,
    question_iff_tabary_mixed, question_iff_mixed, question_iff_tabary,
    question_iff_classical, question_iff_smooth, question_iff_smooth_pde⟩

end Article
