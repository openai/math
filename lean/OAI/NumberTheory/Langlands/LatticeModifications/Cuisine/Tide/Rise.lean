module

public import OAI.NumberTheory.Langlands.LatticeModifications.TideCross
public import OAI.NumberTheory.Langlands.ULPlan.TotalJump

/-!
# Inclination: moving between records in the same apparatus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K]
variable {I : Type} {S : Theme I} {x : Years K S}

variable {U : UFrame I} {Z : Type}

structure Rise (U : UFrame I) (F : Face) (m : S.Records) (G : Face) (n : S.Records) : Prop where
  face : F ⊆ G
  slots : F.slots = G.slots
  larger : ∀ᶠ i in U.f, (n i).Enlarges (m i)

variable [Serre.Available.{0}] (x) (m n : S.Records)

def climbs (U : UFrame I) (a : Batch (x.machine m).N) :=
  ∀ᶠ i in U.f, glow (x.lamp m) a i = glow (x.lamp n) a i

variable {x m n}

def climb {a} (e : climbs x m n U a) :
    IsoA (meal U (x.lamp m) a) (meal U (x.lamp n) a) :=
  ULPlan.rankedJump e

def RiseSails {F G} (wide : Qty → Prop) (ink : Inlay (x.harbor U F m) Z) (ink' : Inlay (x.harbor U G n) Z) :=
  ∀ t : Buoy I K, t.Valid (x.harbor U F m) → wide t.fare → t.Valid (x.harbor U G n) →
    ∀ (e : climbs x m n U (t.batch (x.harbor U F m))) z,
      (climb e).hom.push (ink.k t z) = ink'.k t z

def RiseCross (x : Years K S) (F : Face) (m n : S.Records) (wide : Qty → Prop)
    (r : Recipe U (x.lamp m) Z) (r' : Recipe U (x.lamp n) Z) :=
  ∀ {q a w d c}, wide q → Swell (x.machine m) (m.station U F) q a w d c →
    ∀ (e : climbs x m n U a) z,
      (climb e).hom.push (r.k q a z) = r'.k q a z

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
