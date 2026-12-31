module

public import OAI.Tactic.SIMD.Vertical.Basic
public import OAI.Tactic.SIMD.Vertical.Multiply
public import OAI.Tactic.SIMD.Vertical.Divide

/-!
# Vertical SIMD API (all operations)

In addition to `Vertical.Basic`:
* `Shift`: `shlConst`, `lshrConst`, `muxSkip`, `shl`, `lshr`
* `Multiply`: `mul`
* `Divide`: `udiv`, `umod`
-/
