module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Tate

/-!
# Effective mixed Tate motives

We use rational Voevodsky motives via the étale, no-transfers
presentation. This file gives the effective extension-closure
definition of mixed Tate. We use a short syntax with cones; this
keeps definition dependencies small.

Separately prove:

* `DAgm` really models a full subcategory of effective motives,
* `IsMT` is precisely extension closure in the triangulated sense,
* the heart characterization and passage to stable motives
  (over the algebraic numbers).

Thus `IsMT` gives the actual mixed Tate motives before formally
inverting the Tate twist.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.DAgm

open CategoryTheory Limits

variable {k : Type} [Field k]

/-- Effective mixed Tate: successive extensions of effective Tate objects. -/
inductive IsMT : DAgm k → Prop
  | zero {M} (h : IsZero M) : IsMT M
  | line (a : ℕ) : IsMT ((Q k).obj (tate k a))
  | iso {M N} : IsMT M → (M ≅ N) → IsMT N
  | extension {A B : Cell (SmFT k)} (f : A ⟶ B) :
      IsMT ((Q k).obj A) → IsMT ((Q k).obj (Cell.cone f)) → IsMT ((Q k).obj B)

end OAI.NumberTheory.Transcendence.DAgm
