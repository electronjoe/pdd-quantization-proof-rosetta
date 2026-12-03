import Statements.Claims

namespace Statements

/-- Negation of Corollary 2 (`cor:sparse`), used as the audit target for the formal Lean 4 counterexample. -/
def cor_sparse_refutation : Prop := ¬ Statements.cor_sparse

end Statements
