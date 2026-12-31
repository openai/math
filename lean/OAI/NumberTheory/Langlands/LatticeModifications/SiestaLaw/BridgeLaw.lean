module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Greenery
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Fan
public import OAI.NumberTheory.Langlands.LatticeModifications.ShortDay

/-!
# Sibling short day
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply PIT _root_.CategoryTheory Emission

/-- Transport from a singleton deck into a mixed sibling deck. -/
class SiestaLaw : Prop where
  sheen [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {p : x.Buttons}
      {s : ℕ → ℕ} {d F} {m : T.Records} :
    x.ShortDay U p s d F m →
    ((x.stage U).bill F m).Polished F.cone (F.light s) ∧
    Nonempty (((x.stage U).bill F m).test.Pencil (F.degrees s) (F.window F))
  saleIso [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {p : x.Buttons}
      {s : ℕ → ℕ} {a : Card U} {d F} {m n : T.Records} {r : ℝ} :
    x.ShortDay U p s {a} F m →
    x.ShortDay U p s d F n →
    Theme.Records.Augment U F m F n r →
    a ∈ d → (∀ b ∈ d, b.tempo ≤ a.tempo) →
    ∀ c, (x.stage U).Sale c F m F n r ∧ IsIso (x.next U c F m F n)
  green [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {p : x.Buttons}
      {s : ℕ → ℕ} {d F} {m : T.Records} :
    x.ShortDay U p s d F m →
    ∀ c, ((x.stage U).hedge m F).grove.Green (((x.stage U).scene F m).gen c)

theorem SiestaLaw.coherent [SiestaLaw] [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {p : x.Buttons}
    {s : ℕ → ℕ} {d F} {m : T.Records}
    (h : x.ShortDay U p s d F m) :
    ((x.stage U).hedge m F).Coherent :=
  (SiestaLaw.sheen h).1.basic.guard.mono (fun _ => And.left)

end OAI.NumberTheory.Langlands.LatticeModifications
