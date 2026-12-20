module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.ChernTransfer
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Product
public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.AdelicDescent
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Etale


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

open Arith.Local FinitePlaces

universe u

variable (p : ℕ)

abbrev etaleAwayZ (k : Type) [CommRing k] :=
  Coh.pi (fun ℓ : AuxPrime p => etaleZ k ℓ.num)

namespace Coh

variable {k : Type} [Field k]

/-- Comparison with étale cohomology after extending to geometric adèles.
We include smooth quasi-projectives here (for application to algorithms
with open complements). -/
def Adelically (H : Coh.{u} k qbar) : Prop :=
  ∀ σ : (ℓ : AuxPrime p) → qbar →+* Qpbar ℓ.num,
    Nonempty ((etaleAwayZ p k).Ext (H.extend (GAdp.coeff σ)) (geoInts p) SQP)

variable [Fact p.Prime] [CharP k p]

/-- Crystalline comparison on smooth projectives. -/
def Crystalline (H : Coh.{u} k qbar) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L)
      (σ : qbar →+* L) (e : WittVector p k →+* L),
    Nonempty (H.Ext (Crystalline.V.coh e) σ SP)

structure LocalComparison (H : Coh.{u} k qbar) : Prop where
  adelically : H.Adelically p
  crystalline : H.Crystalline p

end Coh

class ComparisonExistence : Prop where
  master (p : ℕ) [Fact p.Prime] :
    ∃ H : Coh.{u} (res (Qpbar p)) qbar, H.LocalComparison p

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
