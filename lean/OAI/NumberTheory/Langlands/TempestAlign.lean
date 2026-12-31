module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cruise

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Hanger
public import OAI.NumberTheory.Langlands.LatticeModifications.Install

/-!
# Aligned copies and other Era miscellanies

In proofs where the actual venue layout should use native road lanes
definitionally, rewrite at an equal aligned world first.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith FundamentalCurve LatticeModifications GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]

namespace LatticeModifications.Palace

variable (W : Palace S)

abbrev LaneMap := ∀ p e, (W.venue p e).A.S.Region

abbrev seedMap : W.LaneMap := fun p e => (W.venue p e).seed
abbrev testMap : W.LaneMap := fun p e => (W.venue p e).test

abbrev roadMap (l : Set ℕ) : W.LaneMap :=
  fun p e => (W.highway p e).place l

lemma roadMap_seed [W.Installed] : W.roadMap seedLane = W.seedMap :=
  funext fun p => funext fun e => (W.fit p e).seed.symm
lemma roadMap_test [W.Installed] : W.roadMap testLane = W.testMap :=
  funext fun p => funext fun e => (W.fit p e).test.symm

@[implicit_reducible]
def resetLayout (a b : W.LaneMap) : Palace S :=
 { W with
    venue := fun p e =>
      { W.venue p e with seed := a p e, test := b p e } }

@[implicit_reducible]
def aligned := W.resetLayout (W.roadMap seedLane) (W.roadMap testLane)

lemma aligned_eq [W.Installed] : W.aligned = W := by
  rw [aligned, W.roadMap_seed, W.roadMap_test]; rfl

end LatticeModifications.Palace

namespace ArithmeticShtukas

variable {g : Config F}

namespace Agora

variable (W : Agora g)

@[implicit_reducible]
def resetLayout (a b : W.LaneMap) : Agora g :=
 { W with
    venue := (W.toPalace.resetLayout a b).venue
    welcome := fun d h =>
      { W.welcome d h with
          still := (W.welcome d h).still } }

@[implicit_reducible]
def aligned := W.resetLayout (W.roadMap seedLane) (W.roadMap testLane)

lemma aligned_eq [W.Installed] : W.aligned = W := by
  rw [aligned, W.roadMap_seed, W.roadMap_test]; rfl

end Agora

variable [Serre.Available.{0}] [Brew] [Blend]

namespace Olympus

variable (W : Olympus g)

@[implicit_reducible]
def resetLayout (a b : W.LaneMap) : Olympus g :=
 { toAgora := W.toAgora.resetLayout a b
   t := fun d h => { W.t d h with M := (W.t d h).M } }

@[implicit_reducible]
def aligned := W.resetLayout (W.roadMap seedLane) (W.roadMap testLane)

lemma aligned_eq [W.Installed] : W.aligned = W := by
  rw [aligned, W.roadMap_seed, W.roadMap_test]; rfl

end Olympus

namespace Hanger

variable (W : Hanger g)

@[implicit_reducible]
def resetLayout (a b : W.LaneMap) : Hanger g :=
 { W with toOlympus := W.toOlympus.resetLayout a b }

@[implicit_reducible]
def aligned := W.resetLayout (W.roadMap seedLane) (W.roadMap testLane)

lemma aligned_eq [W.Installed] : W.aligned = W := by
  rw [aligned, W.roadMap_seed, W.roadMap_test]; rfl

end Hanger
end ArithmeticShtukas
end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cruise

open LatticeModifications Filter

variable {B : Backdrop} {P Q : WireSys B.N} {Ω : Store.{0}}
    {I J : Type} {U : UFrame I} {V : UFrame J}
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S}
    {x : Ship Ω P.op} {y : Ship Ω Q.op}
    {v : I → x.View} {w : J → y.View} {b : U.Branch V}
    [Serre.Available.{0}] [TicketKit] {d : Cruise x v y w b} {s : g.Shop}

/-- In particular applies on any licensed ferry in the Era capsule. -/
lemma Fair.closed (h : d.Fair s) {m n} :
    ∀ᶠ i in U.f, ∀ e, (((d.shift s).calendar.scope m n).foot i e).lens.Closed :=
  (show ∀ᶠ i in U.f, d.Fine s i from h).mono fun _ hi e =>
    (hi.printed.ticket _ _ e).closed

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Tempest.Cruise
