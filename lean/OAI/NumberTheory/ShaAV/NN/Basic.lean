module
public import OAI.NumberTheory.ShaAV.Smooth.Basic
public import Mathlib.Data.Finsupp.Weight

/-!
# Coordinates for asymptotically dense packets of jets

This file defines the fixed choice of degree, linear parameters and degree
slack. See `ShaAV.NN.Theory` for their specifications.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV

structure NN.Config (X : AV) where
  e : ℕ
  e_pos : 0 < e
  param : X.Params
  slack : ℕ

class NNData where
  data (X : AV) : NN.Config X

namespace AV

variable [NNData] (X : AV)

/-- Degree (the leading Hilbert coefficient times `g!`). -/
def e : ℕ := (NNData.data X).e

theorem e_pos : 0 < X.e := (NNData.data X).e_pos

instance : NeZero X.e := ⟨X.e_pos.ne'⟩

/-- Choice of linear parameters at the origin. -/
def param : X.Params := (NNData.data X).param

/-- Weight for jet multi-indices: parameters have degree `e`, except the last has degree `1`. -/
def wt (i : Fin X.g) : ℕ := if i.val + 1 = X.g then 1 else X.e

theorem wt_pos (i : Fin X.g) : 0 < X.wt i := by unfold wt; split; exact Nat.one_pos; exact X.e_pos

theorem wt_le (i : Fin X.g) : X.wt i ≤ X.e := by unfold wt; split; exact X.e_pos; exact le_rfl

instance : Fact (∀ i, 0 < X.wt i) := ⟨X.wt_pos⟩

/-- Additive degree slack for jet surjectivity and Hilbert bounds. -/
def jetSlack : ℕ := (NNData.data X).slack

end AV

end SAV
