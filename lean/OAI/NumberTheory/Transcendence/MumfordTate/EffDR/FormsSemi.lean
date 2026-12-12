module

public import OAI.NumberTheory.Transcendence.Geo.Log.Forms
public import OAI.NumberTheory.Transcendence.Eff.AlgDefs

/-! # Interface for equality of ordinary forms -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

/-- Semidecide vanishing of ordinary relative differential forms
over effectively presented rings. -/
def FormsSemi : Prop :=
  Can (ALL (R A : Type) [CommRing R] [CommRing A] [ERep R] [ERep A] (f : R →+* A),
    enumRing R ⟶ₑ enumRing A ⟶ₑ getE ⇑f ⟶ₑ
    INPUT l : List (A × List A),
      let D := Diff.over (Prelog.triv A) f
      semi ((l.map fun (a,bs) ↦ D.of a * (bs.map D.Dx).prod).sum = 0))

end OAI.NumberTheory.Transcendence.Effective
