module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Polarized
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loose
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FarmMap
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Active
public import OAI.NumberTheory.Langlands.AG.NormalDefs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# A stock of stages

Unramified refinements over fixed trait, fixed precision and varying
screens. Each model has a margin (`Loose`), which needn't be uniform
over models. One activation still works on **all** models in the stock.

These are definitions. In applications the level bound may need to be
taken sufficiently high depending on the shape.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

variable {R : Roster} {S : Shape R}

structure Model.Nice {O : Layer S} {T : Trait S} (M : Model O T) : Prop extends M.Polarized where
  normal : NormalP M.space

/-- Fixed parameters for a directed stock. -/
structure Ordnance (S : Shape R) where
  D : Setting R
  T : Trait S
  N : Precision S
  floor : ℕ
  depth : ℝ
  positive : 0 < depth

namespace Ordnance

variable (A : Ordnance S)

structure Rig where
  O : Layer S
  r : Reading A.D O
  M : Model O A.T
  nice : M.Nice
  loose : M.Loose A.N
  high : A.floor ≤ O.level

namespace Rig

variable {A} (X Y : A.Rig)

abbrev screen : Screen A.D S := ⟨X.O, X.r⟩

abbrev farm : Farm X.O := X.M.farm

/-- Refinement from `X` to `Y`, map of spaces in the reverse direction. -/
structure Arrow where
  map : Y.M.Map X.M
  unit : map.layer.e = 1
  reads : map.layer.Reads Y.r X.r
  equivariant : Y.M.act.Equivariant X.M.act map.map

namespace Arrow

def refl : X.Arrow X where
  map := .refl _
  unit := rfl
  reads := .refl _
  equivariant := X.M.act.equivariant_id

variable {X Y} {Z : A.Rig}

def trans (a : X.Arrow Y) (b : Y.Arrow Z) : X.Arrow Z where
  map := b.map.trans a.map
  unit := by change b.map.layer.e * a.map.layer.e = 1; rw [a.unit,b.unit,mul_one]
  reads := b.reads.trans a.reads
  equivariant := b.equivariant.trans a.equivariant

def special (a : X.Arrow Y) :
    Special.Map a.map.layer Y.farm.special X.farm.special :=
  a.map.special

end Arrow

instance : Preorder A.Rig where
  le X Y := Nonempty (X.Arrow Y)
  le_refl X := ⟨.refl X⟩
  le_trans _ _ _ := Nonempty.map2 Arrow.trans

lemma le_iff : X ≤ Y ↔ Nonempty (X.Arrow Y) := Iff.rfl

lemma Arrow.le {X Y : A.Rig} (a : X.Arrow Y) : X ≤ Y := ⟨a⟩

/-- Stock based at a refined rig. -/
abbrev Above := {Y : A.Rig // X ≤ Y}

end Rig

variable {F : FieldOver R.toGround}

structure Active (C : Scene S F) (t : unitBall F.K) : Prop where
  nonzero : t ≠ 0
  small : ‖t‖ < 1
  depth : -Real.log ‖t‖ = A.depth
  compatible : ∃ e, C.At (A.T.offset A.N t e)

variable {A} {C : Scene S F} {t : unitBall F.K}

lemma Active.rig (h : A.Active C t) (X : A.Rig) : X.M.Active C t := by
  obtain ⟨e,he⟩ := h.compatible
  exact ⟨h.nonzero, h.small, A.N, e, X.loose.flex, he⟩

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
