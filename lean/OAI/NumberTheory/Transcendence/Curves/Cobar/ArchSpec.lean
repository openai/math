module

public import OAI.NumberTheory.Transcendence.Curves.Cobar.TateSpec
public import OAI.NumberTheory.Transcendence.Curves.Integrals.PathOps
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.HConjugate

/-! # Realization of ordinary punctured line paths -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Curves

open MumfordTate Groups

def ArchPathRealization : Prop := PathTateRealization (archRule qbar)

def PathConjugates : Prop :=
  ∀ σ : GalC,
    OrdinaryPairs qbar
      (fun _ _ _ X Y => HConjugate σ X.toSys Y.toSys) σ.toRingHom

end OAI.NumberTheory.Transcendence.Curves
