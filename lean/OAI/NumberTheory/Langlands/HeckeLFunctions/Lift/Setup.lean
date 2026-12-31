module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Pull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Display

/-! # Data for constructing lift extensions -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k]

/-- Orders and decorations for a display. -/
structure Setup (D : Display k) (P : Type) where
  ord : Orders D P
  family : Deco.Family D

namespace Setup

variable {D : Display k} {P : Type} (U : Setup D P)

/-- Decoration of a test. -/
abbrev dec (X) := U.family.dec X

/-- Evaluation on meromorphic ring is possible on the deletion. -/
abbrev Access (s : U.ord.S) (X : D.Test) : Prop :=
  Reg.Lands (U.dec X).mer ((U.ord.patch s).on X)

/-- Evaluate at meromorphic generic points. -/
abbrev eval {s X} (h : U.Access s X) : U.ord.O s X ⟶ (U.dec X).Mer :=
  Reg.evalO (U.dec X).mer h

variable [AddCommGroup P] [Module ℝ P] [Lattice P]

/-- Properties of a setup. -/
class Good : Prop where
  law : U.ord.Law
  gates : U.ord.Gates
  exact : U.family.Exact
  denom (X) : (U.dec X).denom = U.ord.denom X

instance [U.Good] : U.ord.Law := Good.law

instance [U.Good] : IsSiteMap U.family.displayMap := Good.exact.isSiteMap

lemma access [U.Good] (s X) : U.Access s X :=
  Good.gates.lands _ _ fun _ hx => (U.dec X).mer_unit (by rw [Good.denom]; exact hx)

variable [U.Good] {s t : U.ord.S} {X Y : D.Test}

/-- Evaluation using good setup. -/
abbrev toMer (s X) := U.eval (U.access s X)

lemma inc_toMer (s X) : U.ord.inc s X ≫ U.toMer s X = (U.dec X).mer :=
  Reg.inc_evalO ..

lemma pull_toMer (s) (f : X ⟶ Y) :
    U.ord.pull s f ≫ U.toMer s X = U.toMer s Y ≫ (U.family.hom f).merMap := by
  unfold Orders.pull toMer eval
  erw [Reg.pullO_evalO, Reg.evalO_comp]
  exact Reg.congr_evalO (U.family.hom f).mer_merMap.symm

lemma res_toMer (h : s ≤ t) (X) : U.ord.res h X ≫ U.toMer t X = U.toMer s X :=
  Reg.resO_evalO ..

variable {D' : Display k} {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  (U' : Setup D' P')

omit [U.Good] in
/-- Changeless decorations or a transfer of decorations, along with order comparison. -/
structure Compare (F : DisplayMap D' D) (φ : P →ₗ[ℝ] P') : Prop where
  mapping : U.family.Mapping U'.family F
  ord : U.ord.Comparable U'.ord F φ

variable [U'.Good] {F : DisplayMap D' D} {φ : P →ₗ[ℝ] P'} {t : U'.ord.S}

lemma transport_toMer (h : U.Compare U' F φ) (a : U.ord.Transports U'.ord F φ s t) (X) :
    a.map X ≫ U'.toMer t X = U.toMer s _ ≫ (h.mapping X).merMap := by
  unfold Orders.Transports.map toMer eval
  rw [Reg.resO_evalO, Reg.evalO_comp]
  exact Reg.congr_evalO (h.mapping X).mer_merMap.symm

end Setup
end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
