module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.CurveOne
public import OAI.NumberTheory.Transcendence.Groups.RSys.FullOn

/-! # Level-one structures for Jacobians -/

@[expose] public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell Groups

/-- Weight −1 of abelian variety type. -/
structure AVType {n : Type} [DecidableEq n] [Fintype n] (X : HSys n) : Prop where
  mhs : X.IsMHS id
  wt : X.PureWeight id (-1)
  pol : X.Polarizable weilParam hTate
  van : X.F id 1 = ⊥

noncomputable abbrev HOne (ρ : HT → Gauge qbarMap) {X : Cell (SchFT qbar)}
    {n : Type} [DecidableEq n] [Fintype n] (r : X.Frames qbarMap 1 n) : HSys n :=
  r.nsys.dual.restrict qbar ρ

/-- Basic facts about the Hodge action. -/
structure Tracks (ρ : HT → Gauge qbarMap) : Prop where
  tate : nTate.restrict qbar ρ = hTate
  mhs {n : Type} [DecidableEq n] [Fintype n] {X : Cell (SchFT qbar)}
    (r : X.Frames qbarMap 1 n) : (HOne ρ r).IsMHS id
  compact {n : Type} [DecidableEq n] [Fintype n]
    {X : SchFT qbar} (h : IsCompactCurve X)
    (r : (single X).Frames qbarMap 1 n) : AVType (HOne ρ r)

def FullAV (ρ : HT → Gauge qbarMap) : Prop :=
  ∀ {n : Type} [DecidableEq n] [Fintype n] {A : AGp (Sp qbar)}, A.AbVar →
    ∀ r : (single A.alg).Frames qbarMap 1 n, (r.nsys.dual.sum nTate).FullOn ρ

end OAI.NumberTheory.Transcendence.MixedTate
