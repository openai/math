module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.Frozen
public import OAI.NumberTheory.Langlands.LatticeModifications.Kettle.IceLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Census.Radiant.Warrant
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-!
Ice via Vital and Warrant.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p}

open Link Campaign Filter
attribute [local instance_reducible] Roster.duo Spark.diadem

variable [GenericKit.{0}] {N : LabelKit} {R : RateAtlas N} [Serre.Available.{0}]

theorem winter [WarrantLaw.{0,0}] {f : Fleet R p} {c : Census}
    (vit : Fleet.Vital.{0} f l)
    (shelf : f.ShelfLaw l FieldSetup.Scope.Quake.Divided)
    (rc : c.Radiant) : IceLaw f l c := by
  intro L h s m k ok
  apply freeze
  intro I y U _ r a d δ g T P hr hv live v vw valid
  have hot := (vit r T.D T.has v P hr valid).1 (by
    rw [funext vw]
    exact tendsto_const_nhds)
  refine ⟨fun X hx => ?_, shelf r T.D T.has hr ?_ live vw valid⟩
  · exact rc.warrant ok X hx (g.guard h) ((g.guard h).watcher_views r.v) (s.fits h hr g hv) hot
  · intro z hz
    left
    change (y z).Ordinary
    rw [g.shape z (by rwa [← g.slots])]
    exact h.ordinary

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
