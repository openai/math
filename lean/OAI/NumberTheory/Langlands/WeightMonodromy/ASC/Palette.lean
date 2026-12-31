module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Flag

/-!
# Passive symbols for ASC

Data of markers on passive alphabets,
before imposing geometric/metric conditions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open GaloisReciprocity

/-- Alphabet shape for ASC.

All tags live on a single register
`full = core × Fresh = (Hot × Rest) × Fresh`. For activation
we'll also use `core` alone (and doubled to `core × core`).
`Hot` is the register affected by the twist; complementary part
`dry` of `full` is used in passive return.
-/
structure Stock where
  Hot : Alphabet
  Rest : Alphabet
  Fresh : Alphabet

namespace Stock

variable (P : Stock)

def core : Alphabet := P.Hot.prod P.Rest

def dry : Alphabet := P.Rest.prod P.Fresh

def full : Alphabet := P.core.prod P.Fresh

def corePort : Port P.core P.full := .left _ _

def dryPort : Port P.dry P.full := (Port.right _ _).prod (.refl _)

end Stock

/-- Tags/wirings for a system of labels `G` and probes `I`. -/
structure Palette (S : Static) (G I : Type) extends Stock where
  /-- Low source, cold along a hidden word. -/
  x (g : G) : S.Flag toStock.core
  /-- First "keep" tag; "wound" on the label to attain a low-slot price. -/
  k (g : G) : S.Flag toStock.core
  /-- Second keep tag (label-independent). -/
  k' : S.Flag toStock.core
  /-- Whole-core cooling, used on a copy in the latch step. -/
  cold : S.Flag toStock.core
  /-- Opposite. -/
  heat : S.Flag toStock.core
  /-- Gate used with cooled copy. -/
  latch : Lab.Gate (toStock.core.prod toStock.core) (toStock.core.prod toStock.core)
  /-- High probe; wound to attain high-slot price. -/
  y (i : I) (h : G) : S.Flag toStock.full
  /-- "Dry" passive tag analogous to high probe, meant to match it
  after a change of variables. -/
  z (i : I) : S.Flag toStock.dry
  /-- Shear shifting z by a nuisance phase. -/
  hook (i : I) (g h : G) : Lab.Gate toStock.full toStock.full

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
