module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Admission
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Augment
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus

/-!
# Bare day laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.CategoryTheory DG Supply Emission

namespace Emission.Years

variable [Serre.Available.{0}]
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable (x : Years K T) (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ)

/-- Day service expected at bare years. -/
structure Day : Prop where
  polished {d F m} : x.Age U p s d F m →
    ((x.stage U).bill F m).Polished F.cone (F.light s)
  lights {d F m} : x.Age U p s d F m → ∀ c, (x.stage U).Lights c F m
  sale {d F m d' G n r} :
    x.Age U p s d F m → x.Age U p s d' G n →
    Theme.Records.Augment U F m G n r →
    ∀ c, (x.stage U).Sale c F m G n r
  incl_iso {d F m d' n r} :
    x.Age U p s d F m → x.Age U p s d' F n →
    Theme.Records.Augment U F m F n r → d ⊆ d' →
    (∃ a ∈ d, ∀ b ∈ d', b.tempo ≤ a.tempo) →
    ∀ c, IsIso (x.next U c F m F n)

/-- Face-entry isomorphism, on admitted faces of the same records.
Direct mode only. -/
def DayPlus : Prop :=
  ∀ {d F m G}, x.Age U p s d F m → x.Age U p s d G m →
    F ⊆ G → F.slots = G.slots → (x.stage U).Admits .direct F G m →
    IsIso (x.next U .direct F m G m)

end Emission.Years

class DayLaw : Prop where
  valid [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      (x : Years K T) (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ) :
    x.Day U p s

class DayPlusLaw : Prop where
  valid [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      (x : Years K T) (U : UFrame I) (p : x.Buttons) (s : ℕ → ℕ) :
    x.DayPlus U p s

namespace Emission.Years.Age

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {x : Years K T} {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ}
variable {d d' : Deck U} {m n : T.Records} {F G : Face} {r : ℝ}
variable (h : x.Age U p s d F m)
include h

section
variable [DayLaw]

theorem polished : ((x.stage U).bill F m).Polished F.cone (F.light s) :=
  (DayLaw.valid x U p s).polished h

theorem prod : ((x.stage U).bill F m).Production F.cone (F.light s) :=
  h.polished.toProduction

theorem lights (c) : (x.stage U).Lights c F m :=
  (DayLaw.valid x U p s).lights h c

theorem sale (c) (k : x.Age U p s d' G n)
    (a : Theme.Records.Augment U F m G n r) : (x.stage U).Sale c F m G n r :=
  (DayLaw.valid x U p s).sale h k a c

theorem incl_iso (c) (k : x.Age U p s d' F n)
    (a : Theme.Records.Augment U F m F n r)
    (e : d ⊆ d') (f : ∃ a ∈ d, ∀ b ∈ d', b.tempo ≤ a.tempo) :
    IsIso (x.next U c F m F n) :=
  (DayLaw.valid x U p s).incl_iso h k a e f c

end

theorem enter_iso [DayPlusLaw] (k : x.Age U p s d G m)
    (sub : F ⊆ G) (slots : F.slots = G.slots)
    (a : (x.stage U).Admits .direct F G m) :
    IsIso (x.next U .direct F m G m) :=
  DayPlusLaw.valid x U p s h k sub slots a

end Emission.Years.Age

end OAI.NumberTheory.Langlands.LatticeModifications
