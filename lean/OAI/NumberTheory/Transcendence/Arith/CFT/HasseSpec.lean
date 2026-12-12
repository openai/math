module

public import OAI.NumberTheory.Transcendence.Arith.Adele.Norm

/-!
# Hasse norm theorem (interface)
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

def HasseNorm : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    [IsGalois K L] [IsCyclic Gal(L/K)] (x : Kˣ),
    (∃ y : Lˣ, Units.map (Algebra.norm K) y = x) ↔
    ∀ (v : Place K) (w : Place L) (h : w.comap (algebraMap K L) = v),
      v.algebraUnits x ∈ (Place.normMap h).range

end OAI.NumberTheory.Transcendence.Arith.CFT
