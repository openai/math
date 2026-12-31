module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet
public import OAI.NumberTheory.Langlands.LatticeModifications.Vocal.VocalScore
public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned

/-!
# Sufficiency conditions for fleet-local laws

This file does not state any coherence (e.g., arithmetic) between
evaluations: it describes the hypotheses used for the
**scalar-local** (and uniform) laws.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands
open scoped Ac
open EN

variable [GenericKit.{0}] {K : LabelKit}
  {R : RateAtlas K} {p : Nat.Primes} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C]

/-- Richer package than `Vox`, including chip-independent realization. -/
structure Vocalist (R : RateAtlas K) (p : Nat.Primes) (C : Ac.{0})
    [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] where
  tuner : Tuner
  geo : Geo K
  choir : Choir R geo p
  rep : KitRep K (FB C)
  vocal : Vocal rep geo

namespace Vocalist

open Geometry.Langlands

variable (q : Vocalist R p C)

abbrev vox [VelocityKit.{0}] := q.vocal.vox q.choir q.tuner

structure Valid : Prop where
  choir : q.choir.Valid
  vocal : q.vocal.Good
  scalar : Subsingleton (Eval C)
  realized {A} (x : State q.geo A) :
    ∃ L : LForm (q.rep.fiber.wire A), Finish.mk L = (q.vocal.draw x).val

end Vocalist

namespace Fleet
variable (f : Fleet R p)

structure Consistent (D : Vox R p C) : Prop where
  tuner : D.tuner = f.tuner
  choir : D.choir.Valid
  speed (w : PosReal) (m) :
    Compression.speed (D.geo.pull (R w)) w (D.tuner.scale m) = f.lam m

variable [VelocityKit.{0}]

structure Rigorous : Prop where
  consistent {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C} :
    f.has D → f.Consistent D
  represented {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    [LocalCore C] [SemTensor C] [TailTensor C] {D : Vox R p C} :
    f.has D → ∃ q : Vocalist R p C, q.vox = D ∧ q.Valid

structure Member (q : Vocalist R p C) : Prop extends q.Valid where
  has : f.has q.vox

lemma Rigorous.member {f : Fleet R p} (hf : f.Rigorous) {D : Vox R p C}
    (hd : f.has D) :
    ∃ q : Vocalist R p C, f.Member q ∧ q.vox = D := by
  obtain ⟨q,rfl,h⟩ := hf.represented hd
  exact ⟨q,⟨h,hd⟩,rfl⟩

end Fleet

end OAI.NumberTheory.Langlands.LatticeModifications
