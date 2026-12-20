module
public import Mathlib.Lean.Meta.Simp

public section

/-- More aggressive HX element simp rules, in particular membership
lemmas introducing existential quantifiers. -/
register_simp_attr hx_mem
