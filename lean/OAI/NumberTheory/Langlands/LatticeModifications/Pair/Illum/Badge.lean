module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Punch
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Soak

/-!
# Drenched appointment in a twin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


open Hold Stereo

variable {Z : Type}

/-- Unit frame in a slot. -/
abbrev Slate.Clicks (s : Slate f U m) (F : Face) (w : Qty) :=
  ∃ y, Wave _ U m F s.box w y 1

variable [Serre.Available.{0}]

/-- Credit on frames of unit waves. -/
def Badge (t : Twin) (r : Recipe U (f.lamp m) Z) (wide : Qty → Prop) :=
  ∀ {u v} {a b : Slate f U m}, wide (u+v) →
    a.Clicks t.fx u → b.Clicks t.fy v →
      ∀ z, stepBank U _ (a.frame b r (u+v) z) 0

lemma Badge.mono {t : Twin} {r : Recipe U (f.lamp m) Z} {wide thin}
    (h : Badge t r wide) (w : ∀ q, thin q → wide q) : Badge t r thin :=
  fun e => h (w _ e)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
