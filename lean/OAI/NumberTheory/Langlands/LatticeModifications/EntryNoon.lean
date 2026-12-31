module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.ClearFilm

/-!
# Bare day seams
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open _root_.CategoryTheory DG Supply Emission

/-- Polishing a bare station. -/
class ZenithLaw : Prop where
  polished [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {p : x.Buttons} {s d F m} :
    x.Age U p s d F m →
      ((x.stage U).bill F m).Polished F.cone (F.light s)

/-- Resolution under overlay, for bare. -/
class EveningLaw : Prop where
  incl_iso [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {x : Years K T} {U : UFrame I} {p : x.Buttons} {s d F m d' n r c} :
    x.Age U p s d F m → x.Age U p s d' F n →
    Theme.Records.Augment U F m F n r → d ⊆ d' →
    (∃ a ∈ d, ∀ b ∈ d', b.tempo ≤ a.tempo) →
    (x.stage U).Sale c F m F n r →
      IsIso (x.next U c F m F n)

open PIT

/-- Respecting eventual edge equality. -/
class ClearFilmLaw : Prop where
  clear {I D ι : Type} [AddCommGroup D] {M : Machine I}
      {B : Playbill M D ι} {L : Lab ι} {b : ℕ} :
    B.Production L b → ∀ c, B.grove.Clear ((B.scene L).gen c)

end OAI.NumberTheory.Langlands.LatticeModifications
