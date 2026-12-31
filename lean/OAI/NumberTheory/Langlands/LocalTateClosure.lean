module

public import OAI.NumberTheory.Langlands.LocalTateAPI
import OAI.NumberTheory.Langlands.LocalChar.LocalInputsClosure

/-!
# Closure for LocalTate
-/

public theorem OAI.NumberTheory.Langlands.localTate : LocalTate := by
  have := LocalChar.localInputs
  exact LocalChar.localTheory
