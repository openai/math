/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.NSA.IPredTelescope

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth IPred
set_option autoImplicit false
set_option synthInstance.maxSize 4096


variable {I : Obj.{0}} {G : Scale}

@[internal] def past (i : I) : IPred I :=
  ★(fun j => WellOrderingRel j i)

@[simp] theorem not_past (i : I) : i ∉ past i := by
  standardize; exact irrefl _

theorem past_total {i j : I} (h : i ≠ j) : i ∈ past j ↔ j ∉ past i := by
  standardize with h
  classical
  let : LinearOrder I := linearOrderOfSTO WellOrderingRel
  change i < j ↔ ¬ j < i
  rw [not_lt,lt_iff_le_and_ne]
  simp [h]

theorem telescope [G.Small I] (f : IPred I → G.R) (hf : Legal f := by legal) :
    Scale.sum (fun i => f (plus i (past i)) - f (past i)) = f fullP - f emptyP := by
  refine sum_chain past not_past ?_ ?_ f
  · standardize
    exact fun _ _ _ => _root_.trans
  · intro i j h g; by_contra ne; exact h ((past_total ne).mpr g)
end OAI.NumberTheory.RankCircuits.MW
