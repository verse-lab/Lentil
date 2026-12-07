module

public import Lean

public meta section

open Lean Meta Elab Tactic

namespace LentilLib

-- NOTE: `_root_.observing` captures exceptions without restoring state. The default rollback
-- used by `commitIfNoEx` keeps the failed attempt's info tree. `Term.observing` rolls back even
-- on success, returns a saved state for explicit commit, and rethrows internal exceptions
-- such as postponement.
/-- Runs `x` with error-to-`sorry` recovery disabled. Keeps its state changes on success, and
restores the previous state, including the info tree, before returning a caught exception. -/
def attemptTermElabM (x : Term.TermElabM α) : Term.TermElabM (Except Exception α) := do
  let saved ← saveState
  try
    return .ok (← Term.withoutErrToSorry x)
  catch ex =>
    saved.restore (restoreInfo := true)
    return .error ex

end LentilLib
