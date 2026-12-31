module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spire.Stays
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Preview
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Salad

/-!
# Requesting a boost at a site
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Mandate
open scoped _root_.Topology

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y}
    {I : Type} {M : Machine I}

open Cuisine

/-- Data on one side, omitting the unary station. -/
structure Intent (v : Viewer M) where
  turn : Qty → ℚ → Prop
  d : ℕ
  lights : Prop
  aperture : ℚ
  torches : ℚ → Bool → Plate v.lamp

/-- Request. -/
structure Slate (r : Cab M P) where
  intent : Bool → Intent r.bare
  lease : Bool → Qty → ℚ → Prop
  cross : Bool → Qty → ℚ → ℚ → Worth.Mask S → Prop
  allow : Bool → Qty → ℚ → ℚ → Worth.Mask S → ℝ → Prop
  xi : Bool → Qty → ℚ → Worth.Mask S → ℝ

namespace Slate
variable {r : Cab M P} (b : Slate r)

abbrev side (a : Bool) : Promoter r.bare :=
  { b.intent a with s := r.station (P.side a) }

variable [Serre.Available.{0}]

/-- Horizontal credit as a peeled portion. -/
abbrev epic (a : Bool) : Credit r.U r.bare.lamp :=
  fun x u => ((b.side a).torches u false).salad r.U |>.peel {P.s.slot a} x

@[instance_reducible]
def plan (recipe : Recipe r.U r.bare.lamp (Worth.Mask S)) :
    Plan (r.station P.F) r.bare (Worth.Mask S) where
  side := b.side
  lease := b.lease
  cross := b.cross
  allow := b.allow
  xi := b.xi
  epic := b.epic
  recipe _ := recipe
