module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Exhibition
public import OAI.NumberTheory.Langlands.ED.Code.Matching

/-! Elliptic coordinates on words. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open scoped Ac Space


set_option autoImplicit false

open Spindle
open ED Code Torsion

def Lane.join {w v : Tree} {R : Type} (a : Lane w → R) (b : Lane v → R) :
    Lane (w.pair v) → R :=
  fun ij => Sum.elim (fun i => a (i,ij.2)) (fun i => b (i,ij.2)) ij.1

variable {D : Ac.{0}} [Tensor D] (z : D)

/-- A marker system of elliptic coordinate functions attached to every tree
word. No label-resolution in this part. -/
abbrev Coil := ∀ w : Tree, (Lane w → ℤ) → P → Mor (w.eval z) (w.eval z)

variable {z} [Space D] [Phases] [Division] [TorsionData]

/-- Conditions on the functions as presented in generic (raw) endomorphisms. -/
structure Coil.Valid (F : Coil z) : Prop where
  zero (w) (s) : F w 0 s = 0
  coordinates (w) : Coordinates (F w)
  iso (w) {p : Lane w → ℤ} : p ≠ 0 → ∀ s, (F w p s).IsIso
  left (w v : Tree) {p} : p ≠ 0 → ∀ s,
    F (w.pair v) (Lane.join p 0) s = F w p s ▷ₐ v.eval z
  right (w v : Tree) {p} : p ≠ 0 → ∀ s,
    F (w.pair v) (Lane.join 0 p) s = w.eval z ◁ₐ F v p s

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
